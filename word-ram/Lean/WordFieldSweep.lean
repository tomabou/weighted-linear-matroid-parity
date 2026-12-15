import WordFieldShear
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
  {name : Nat→Nat} {S T U : Store F} {i j r d top b n m c k : Nat}
  {es fs : List (Op F)}
open ParityProjection (perform turn)
open ForestLine (Touch)
variable {xs : List Nat}

theorem denseCard (s : Frontline F P) (i r : Nat) :
    (erase s i r).desk.shelf.M=dense s.desk.shelf.M ((card s i r).code F) := by
  funext l k
  change perform s.desk.shelf.M (s.desk.clearOp i r) l k=_
  cases side : s.desk.s.g.pos (s.desk.s.entry i) <;>
    simp only [perform,Desk.clearOp,ParityGuard.create,side,Bool.false_eq_true,ite_false,
      ite_true,ParityProjection.col,turn,Cue.code,card,StencilGraft.op,axisCol,
      Bool.not_false,Bool.not_true,dense,FiveStore.colCoeff,FiveStore.rowCoeff,List.mem_singleton]
  · by_cases eq : k=i
    · simp only [eq,ite_true];exact sign _ _ _ _
    simp only [eq,ite_false,Semiring.zero_mul,AddCommMonoid.add_zero]
  by_cases eq : l=i
  · simp only [eq,ite_true];exact sign _ _ _ _
  simp only [eq,ite_false,Semiring.zero_mul,AddCommMonoid.add_zero]

theorem issue (v : Visit sc u w s i z) (h : Model s name top S) (e : stage s i=some r)
    (b : Nat) :
    ∃ T,Counted b S T [(rename name (card s i r)).code F] 0 2 ∧
      Model z name top T := by
  obtain ⟨⟨plus,pr,key⟩,_⟩ := stageEq.mp e
  have st := v.beforeStation
  have a := st.armed.ready.live
  have o := st.armed.ready.side
  have edge : Touch s.desk.shelf.M r (s.desk.s.entry i) := a.links _ _ plus pr
  have ne : i≠s.desk.s.entry i := fun eq=>
    (a.book.parent _ _ plus pr).2.2.1 ((congrArg _ eq).symm.trans plus)
  have free := owns.anchored st.escrow.toNetwork key
  have nz : (if axisCol s i then s.desk.shelf.M r (s.desk.s.entry i)
      else s.desk.shelf.M (s.desk.s.entry i) r)≠0 := by
    rcases edge with x|x
    · obtain ⟨_,bud⟩ := a.sparse.2 _ _ x
      simpa [axisCol,o.2 _ bud] using x
    obtain ⟨bud,_⟩ := a.sparse.2 _ _ x
    simpa [axisCol,o.1 _ bud] using x
  have hd : live s (s.desk.s.entry i) := (st.escrow.marks _ _ key).1
  have hi : live s i := a.live plus
  have hr : live s r := a.live (a.book.parent _ _ plus pr).1
  obtain ⟨T,done,own,upd⟩:=graft h hd hi hr nz free ⟨ne,key⟩ b
  have bl := blankShear h.blank (h.lt _ hi) upd
  have eq : Match (erase s i r) name T := by
    intro l ml k mk
    rw [denseCard]
    exact pullShear h hd hi hr upd l ml k mk
  refine ⟨T,done,?_⟩
  cases v with
  | skip _ _ q =>
    refine ⟨h.toIndexed,?_,bl,own⟩
    intro l ml k mk
    rw [←inactive q (stageEq.mp e).1]
    exact eq _ ml _ mk
  | @edit l h₀ p key =>
    have same := Option.some.inj (e.symm.trans (issued p h₀.armed.ready.live h₀.armed.ready.side key))
    subst l
    exact ⟨⟨h.lt,h.inj⟩,eq,bl,own⟩

def code (F : Type) (name : Nat→Nat) (xs : List Cue) :=
  xs.map (fun e=>(rename name e).code F)

theorem scan (p : Pass sc u w s xs z) (h : Model s name top S) (b : Nat) :
    ∃ T,Counted b S T (code F name (deck s xs)) 0 (2*xs.length) ∧ Model z name top T := by
  induction p generalizing S with
  | stop => exact ⟨_,Counted.nil _ _,h⟩
  | @more s y z i xs v trail ih =>
    rw [deck]
    cases e : stage s i with
    | none =>
      have eq := v.missed e
      subst y
      obtain ⟨T,done,post⟩:=ih h
      exact ⟨T,done.le (Nat.le_refl _) (by rw [List.length_cons];omega),post⟩
    | some r =>
      obtain ⟨U,do1,post1⟩:=issue v h e b
      obtain ⟨T,do2,post⟩:=ih post1
      rw [deckEq v.structural.1 v.structural.2.1] at do2
      exact ⟨T,(do1.plus do2).le (Nat.le_refl _) (by rw [List.length_cons];omega),post⟩

theorem pass (p : Pass sc u w s (order s) z) (h : Model s name top S) (b : Nat) :
    ∃ T,Counted b S T (code F name (deck s (order s))) 0 (2*s.width) ∧ Model z name top T := by
  simpa only [order,List.length_mergeSort,Frontline.width] using scan p h b

#print axioms pass
end WordField
