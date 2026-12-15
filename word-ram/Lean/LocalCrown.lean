import LocalClear
/-! A root entrance enclosing all real lines necessarily empties the search frontier; the eligible event is exhaustion of the parent. -/
namespace LocalSplice
open Lean.Grind ParityBud ParityCode ParityConnectGate RebuildGeometry RebuildMove
  RebuildLive RebuildLimbs RebuildChildren RebuildPrices RebuildGateGeometry RebuildScan
  RebuildVirtual RebuildGraftDual RebuildSlack RebuildPartition RebuildGraft RebuildMachine
  RebuildHistory RebuildProgram RebuildFamily RebuildBorderShape RebuildBirth RebuildBorder
  RebuildRep RebuildSupport LocalMarks LocalDiscover LocalPick LocalGrowth LocalProgram
  LocalUnits LocalReserve LocalDriver

variable {F P : Type} [Field F] [IntModule P] [LE P] [LT P]
  {s : State F P} {H J : Nat} {rs : List Nat} {d : Scores}
  {B N : List Nat} {i : Nat}
  {j : Nat} (e : Entrance s rs H d)
open RebuildSelect

structure Wrapped (e : Entrance s rs H d) : Prop where
  root : e.r = tip s.w H
  includes : ∀ i ∈ ends s.w.G, s.w.S H i = true → portion e i = true

variable [DecidableEq F] [DecidableEq P] [DecidableLE P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P] (sc : Scalars P)
  (w : Wrapped e) (p : (ends s.w.G).Perm (B++N)) (a : Axis s B N)
include w

omit [DecidableLE P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem enclosed (m : i ∈ ends (result e).w.G) (sH : (result e).w.S H i = true) :
    (result e).w.S (key s) i = true := by
  have l : i ∈ s.w.panel := List.mem_append_left _ m
  exact (oldAt e l).trans (w.includes _ m ((oldMask e (layer e.work).root l).symm.trans sH))

include sc

theorem uniqueChild (m : j ∈ children (result e).w H) : j = key s := by
  have l := layer (resume e sc)
  obtain ⟨i,u,t⟩ := l.inhabited _ m
  exact l.disjoint _ m _ (freshChild e sc) _ t
    (enclosed e w u ((l.proper _ m).2 _ t))

theorem wherePos (m : i ∈ (result e).w.panel) (sH : (result e).w.S H i = true)
    (nonneg : 0 ≤ sign (result e).w H (reflect e) i) :
    i = e.r ∨ (result e).w.S (key s) i = true := by
  have l := layer (resume e sc)
  by_cases h : i = tip (result e).w H
  · exact .inl (h.trans ((oldTip e (layer e.work).root).trans w.root.symm))
  right
  cases q : lookup (result e).w H i with
  | none => exact enclosed e w (lone l m sH q h) sH
  | some j =>
    obtain ⟨jmem,pj⟩ := locate q
    rw [uniqueChild e sc w jmem] at pj
    rcases pj with r|rfl
    · exact r
    rw [(orientation e sc).2] at nonneg
    omega

theorem noMinus : negative (result e) H (reflect e).σ = none := by
  apply List.find?_eq_none.mpr
  intro j m
  rw [uniqueChild e sc w m]
  simp [reflect]

include p a

theorem noClash (nz : Touch (result e).M i j) (x : (result e).w.S H i = true)
    (y : (result e).w.S H j = true)
    (other : ¬sameChild (result e).w (children (result e).w H) i j)
    (ans : 0 < sign (result e).w H (reflect e) i + sign (result e).w H (reflect e) j) :
    False := by
  have v := (resume e sc)
  obtain ⟨l,r⟩ : i ∈ (result e).w.panel ∧ j ∈ (result e).w.panel :=
    nz.elim (v.active.valid.support i j) (fun t => (v.active.valid.support _ _ t).symm)
  have li := (signBound (layer v) v.scores l x).2
  have lj := (signBound (layer v) v.scores r y).2
  rcases wherePos e sc w l x (by omega) with rfl|hx <;>
    rcases wherePos e sc w r y (by omega) with rfl|hy
  · exact nz.elim (fun t => t (v.active.simple _)) (fun t => t (v.active.simple _))
  · exact clear e p a hy nz
  · exact clear e p a hx nz.symm
  exact other ⟨_,freshChild e sc,hx,hy⟩

theorem noCollision : hit (result e) H (reflect e).a (reflect e).σ = none := by
  cases h : hit (result e) H (reflect e).a (reflect e).σ with
  | none => rfl
  | some pair =>
    obtain ⟨i,j⟩ := pair
    obtain ⟨nz,x,y,_,other,ans⟩ := conflict h
    exact False.elim (noClash e sc w p a (.inl nz) x y other ans)

theorem noWinner : winner sc (result e) H (children (result e).w H) = none := by
  have v := resume e sc
  have closure := closed v.active.valid (laminar v.active.toHealthy)
    v.active.occupied (layer v).root v.scores.bare (noMinus e sc w) (noCollision e sc w p a)
  cases h : winner sc (result e) H (children (result e).w H) with
  | none => rfl
  | some pair =>
    obtain ⟨i,j⟩ := pair
    obtain ⟨_,r,z⟩ := LocalPayment.occurrence sc v closure h
    apply False.elim
    apply noClash e sc w p a r.edge.1 r.ir r.iy r.diff
    have pos : sign (result e).w H (reflect e) i = 1 := r.sender
    have pos' : sign (result e).w H (reflect e) j = 1 := z
    omega

theorem fullPayment :
    delta sc (result e) H (children (result e).w H) = s.p.q H := by
  rw [delta,noWinner e sc w p a,time,oldCut e (s.keys (layer e.work).root)]

#print axioms enclosed
#print axioms uniqueChild
#print axioms wherePos
#print axioms noMinus
#print axioms noClash
#print axioms noCollision
#print axioms noWinner
#print axioms fullPayment

end LocalSplice
