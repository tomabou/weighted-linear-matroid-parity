import LocalOne
/-! The second actual priority read is the parent-tip / mate collision. -/
namespace LocalOne
open LocalSplice
open Lean.Grind ParityBud ParityCode ParityConnectGate RebuildGeometry RebuildMove
  RebuildLive RebuildLimbs RebuildChildren RebuildPrices RebuildGateGeometry RebuildScan
  RebuildVirtual RebuildGraftDual RebuildSlack RebuildPartition RebuildGraft RebuildMachine
  RebuildHistory RebuildProgram RebuildFamily RebuildBorderShape RebuildBirth RebuildBorder
  RebuildRep RebuildSupport LocalMarks LocalDiscover LocalPick LocalGrowth LocalProgram
  LocalUnits LocalReserve LocalDriver

variable {F P : Type} [Field F] [IntModule P] [LE P] [LT P]
  {s : State F P} {H J : Nat} {rs : List Nat} {d : Scores}
  {x y : Nat} {w : World}

variable [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  [DecidableEq F] [DecidableEq P]
  (v : Work s rs H empty) (u : Lonely s.w H)
include v u

theorem afterMarks :
    Marked s.w H (line empty (gate s H)) ∧
    sign s.w H (line empty (gate s H)) (tip s.w H) = 1 ∧
    sign s.w H (line empty (gate s H)) (gate s H) = -1 ∧
    sign s.w H (line empty (gate s H)) (other (gate s H)) = 1 := by
  have l := layer v
  have m := (discovered v u).2.1
  have marks := lineMarked v.numbered l v.scores m (outside l u _)
  refine ⟨marks,tipRole l marks.bare _,?_,?_⟩
  · rw [signLone l _ m (outside l u _)]
    simp [line]
  rw [signLone l _ (opposite v.numbered m).1 (outside l u _)]
  simp [line,(swap _).1]

theorem trial (h : s.w.S H x = true) (m : x ∈ s.w.panel)
    (n : 0 ≤ sign s.w H (line empty (gate s H)) x) :
    x = tip s.w H ∨ x = other (gate s H) := by
  by_cases t : x = tip s.w H
  · exact .inl t
  have a := lone (layer v) m h (outside (layer v) u _) t
  obtain ⟨_,m',g⟩ := discovered v u
  right
  apply (u.duo _ m' g _ a h).resolve_left
  intro eq
  rw [eq,(afterMarks v u).2.2.1] at n
  omega

omit v u [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem noQuiet (f : Feasible s.w s.cs s.M s.p) (h : pick s H d = none)
    (edge : tie s x y) (xi : s.w.S H x = true) (yi : s.w.S H y = true)
    (diff : ¬sameChild s.w (children s.w H) x y) (p : sign s.w H d x = 1)
    (q : sign s.w H d y = 1) : False := by
  have impossible (i j) (m : Conflict s H d.a d.σ i j) : False := by
    obtain ⟨a,b⟩ := f.support _ _ m.1
    have mem : (i,j) ∈ pool s.w :=
      List.mem_flatMap.mpr ⟨_,a,List.mem_map.mpr ⟨_,b,rfl⟩⟩
    exact List.find?_eq_none.mp (quiet (d:=d) h) _ mem (offense.mpr m)
  unfold sign at p q
  rcases edge.1 with nz|nz
  · exact impossible _ _ ⟨nz,xi,yi,edge.2,diff,by omega⟩
  exact impossible _ _ ⟨nz,yi,xi,(LocalPick.reverse edge).2,
    fun ⟨_,a,b,c⟩ => diff ⟨_,a,c,b⟩,by omega⟩

theorem actualPP :
    pick s H (line empty (gate s H)) = some (tip s.w H,other (gate s H)) ∨
    pick s H (line empty (gate s H)) = some (other (gate s H),tip s.w H) := by
  obtain ⟨marks,p,_,q⟩ := afterMarks v u
  have l := layer v
  cases eq : pick s H (line empty (gate s H)) with
  | none =>
    obtain ⟨_,m,g⟩ := discovered v u
    obtain ⟨t,inH⟩ := opposite v.numbered m
    have h := (inH _ l.root).trans g
    exact False.elim (noQuiet v.active.valid eq (connection v u t h) (sides l.root).1 h
      (RebuildStart.rootNoChild l.lam l.root (.inl rfl)) p q)
  | some pair =>
    obtain ⟨i,j⟩ := pair
    have e := found v.active.valid l marks eq
    obtain ⟨hi,hj⟩ := inPanel v.active.valid e.edge
    have ne : i ≠ j := by
      intro he
      have t := e.edge.1
      rw [he] at t
      exact t.elim (fun n => n (v.active.simple _)) (fun n => n (v.active.simple _))
    have a := trial v u e.ir hi (by rw [e.sender]; decide)
    have b := trial v u e.iy hj (by rcases e.receive with z|z <;> rw [z] <;> decide)
    rcases a with rfl|rfl <;> rcases b with rfl|rfl
    · exact False.elim (ne rfl)
    · exact .inl rfl
    · exact .inr rfl
    exact False.elim (ne rfl)

#print axioms afterMarks
#print axioms trial
#print axioms noQuiet
#print axioms actualPP

end LocalOne
