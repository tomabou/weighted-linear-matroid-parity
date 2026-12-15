import WordFieldProduce
import WordFieldOrdinary
/-! Label-independent low-rank transitions. Output coordinates need
not be a subset of the incoming ones: they may include genuinely
fresh columns and rows, whose physical addresses are still blank. -/
namespace WordField
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Sweeper
open WordOrbit.Address
open FiveStore (Op Store eval dense width)
open FiveStoreBudget (tick tick_spec adds forced run)
open PortOwnership (Owned Lift)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s z y : Frontline F P} {w : Books P}
  {name : Nat→Nat} {S T U : Store F} {i j r d top b n m k : Nat}
  {es fs : List (Op F)}
namespace Return
open Gate (spec)
variable {B:Desk F P} {c:Cutout} {t:Nat} {pool:Nat→Roster} {mark:Nat→Option Nat}

def reduced (D : Desk F P) (mark:Nat→Option Nat) (c:Cutout) (pool:Nat→Roster) : Frontline F P :=
  ⟨D,fun i=>if i∈c.keys D.s.g.block then none else mark i,pool⟩

theorem graft (d₀ : z.desk.shelf.Sparse)
    (fr : z.desk.shelf.Fresh (z.desk.tag c t d)) (pl : z.desk.s.Plan c t d):
    Change (reduced z.desk z.mark c z.pool) (latch z c t d)
      (birth z.desk.shelf (z.desk.tag c t d)) [] := by
  refine ⟨?_,(latchStep (s:=z) d₀ fr pl).eq⟩
  intro i y mi my own _
  obtain ⟨ne,m⟩:=own
  change (if z.desk.s.g.block i∈c.keys z.desk.s.g.block then none else z.mark (z.desk.s.g.block i))=some y at m
  split at m
  · contradiction
  next out =>
    refine ⟨Shelf.axisRead.mpr (.inl mi),Shelf.axisRead.mpr (.inl my),ne,?_⟩
    change Desk.Response.fuse.next z.desk c d z.mark ((z.desk.clip c t d).s.g.block i)=some y
    rw [(Band.untouched (mark:=z.mark) fr pl (i:=i) mi out).1,Band.retained pl out,m]

theorem drop (old : Change s z (.openAt i j) [d])
    (out : ∀l r,live s l→live s r→owns s.desk s.mark l r→r≠d→
      z.desk.s.g.block l∉c.keys z.desk.s.g.block):
    Change s (reduced z.desk z.mark c z.pool) (.openAt i j) [d] :=by
  refine ⟨?_,old.eq⟩
  intro l r ml mr own ne
  obtain ⟨hl,hr,nn,m⟩:=old.keeps _ _ ml mr own ne
  refine ⟨hl,hr,nn,?_⟩
  change (if z.desk.s.g.block l∈c.keys z.desk.s.g.block then none else z.mark (z.desk.s.g.block l))=some r
  rw [ite_eq_right (out l r ml mr own (fun eq=>ne (List.mem_singleton.mpr eq))),m]

theorem allow (h : Indexed s name top) (sub : ∀l,live z l→live s l) :
    Agree s z name name top top:=
  ⟨⟨fun i m=>h.lt _ (sub i m),fun i j m n=>h.inj _ _ (sub i m) (sub j n)⟩,
    Nat.le_refl _,fun _ _ _=>rfl,fun i no m=>False.elim (no (sub i m))⟩

/-- The old physical directory is sufficient: rank entries in slots just retired
do not need to be cleared, since the address allocator never reuses those slots. -/
theorem execute (h : Model s name top S) (sub : ∀l,live z l→live s l)
    (act : Change s z (.openAt i j) [d]) (b:Nat):
    let op := (spec (.openAt i j)).op s s name
    ∃ T, Counted b S T [op,.retireRow (name d),.retireCol (name d)] 3 0 ∧ Model z name top T:=by
  intro op
  let J:=spec (.openAt i j)
  let X:=J.L s.desk.shelf.M
  let Y:=J.R s.desk.shelf.M
  let R:=FiveStoreBudget.rotate b (FiveStore.augment S (scatter s name X) (scatter s name Y))
  have t:tick b S (installRank s name X Y)=some (R.1,R.2) := rfl
  have first : Counted b S R.1 [op] 1 0 := by
    change Counted b S R.1 [installRank s name X Y] 1 0
    exact ⟨⟨R.2,by rw [FiveStoreBudget.run,t,Option.bind_some,FiveStoreBudget.run,Option.map_some];rfl⟩,
      Nat.le_refl _,Nat.le_refl _,rfl⟩
  obtain ⟨T,k,r⟩:=Evict.trace b R.1 ([d].map name)
  have a:=allow h.toIndexed sub
  obtain ⟨own,eq,_⟩:=r.effect (h.own.rank t) (transfer a act.keeps)
  have bound:=first.plus (remove r)
  refine ⟨T,bound,a.toIndexed,?_,?_,own⟩
  · intro l ml r mr
    have xy:X l*Y r=_:=Gate.unit (.openAt i j) s.desk.shelf.M l r
    rw [act.eq _ ml _ mr,update,←xy,h.eq _ (sub l ml) _ (sub r mr)]
    simp only [eq,(tick_spec t).1,installRank,dense,atLive h.toIndexed _ (sub l ml),
      atLive h.toIndexed _ (sub r mr)]
  intro l r old
  simp only [eq,(tick_spec t).1,installRank,dense]
  rcases old with lc|rc
  · rw [off h.toIndexed _ lc,h.blank _ _ (.inl lc)];grind
  rw [off h.toIndexed _ rc,h.blank _ _ (.inr rc)];grind

#print axioms execute
#print axioms graft
end Return
end WordField
