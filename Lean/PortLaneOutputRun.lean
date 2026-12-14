import PortLaneScanRun

namespace PortLaneOutputRun
open Lean.Grind PortChart ParityCode ParityMachine
open TensorBlocks (Table)
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

open PortLaneScanRun
variable {F P A : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {x : Ctrl F P}

structure Checked (I : List A → Ctrl F P → Prop) (M : A → F) (K : A → Ctrl F P → Prop) (tab : Table) (root cost : Nat) where
  start : ∀ es x, I es x → x.index flag=0 ∧ x.index stopFlag=1
  empty : ∀ x, I [] x → ∃ y, Runs sc u (body tab root) x y cost ∧
    y.index flag=1 ∧ y.index stopFlag=1
  first : ∀ e es x, I (e::es) x → ∃ y,
    Runs sc u (body tab root) x y cost ∧ y.field 1=M e ∧
    (M e=0 → I es y) ∧ (M e≠0 → y.index flag=2 ∧ y.index stopFlag=1 ∧ K e y)

theorem finished {I : List A → Ctrl F P → Prop} {M : A → F} {K : A → Ctrl F P → Prop}
    {tab : Table} {root cost : Nat} (a : Checked (sc:=sc) (u:=u) I M K tab root cost)
    {es : List A} (pre : I es x) :
    ∃ y, Runs sc u (loop tab root) x y ((cost+2)*Answer.visits M es+1) ∧
      y.index flag=(Answer.find M es).flag ∧
      (∀ e, Answer.find M es=.hit e → y.field 1=M e ∧ K e y) := by
  induction es generalizing x with
  | nil =>
    obtain ⟨zero,one⟩ := a.start [] x pre
    have go : ¬test x (.le stopFlag flag) := by simp [test,zero,one]
    obtain ⟨y,h,mark,limit⟩ := a.empty x pre
    have done : test y (.le stopFlag flag) := by simp [test,mark,limit]
    refine ⟨y,(Runs.again go h (Runs.stop _ _ done _)).mono ?_,mark,?_⟩
    · simp [Answer.visits]
    · intro e no; cases no
  | cons e es ih =>
    obtain ⟨zero,one⟩ := a.start (e::es) x pre
    have go : ¬test x (.le stopFlag flag) := by simp [test,zero,one]
    obtain ⟨z,first,cell,cont,accept⟩ := a.first e es x pre
    by_cases empty : M e=0
    · obtain ⟨y,tr,mark,correct⟩ := ih (cont empty)
      refine ⟨y,(Runs.again go first tr).mono ?_,?_,?_⟩
      · simp only [Answer.visits,empty,ite_true,Nat.mul_add,Nat.mul_one]; omega
      · simpa [Answer.find,empty] using mark
      · simpa [Answer.find,empty] using correct
    · obtain ⟨found,limit,which⟩ := accept empty
      have endTest : test z (.le stopFlag flag) := by simp [test,found,limit]
      refine ⟨z,(Runs.again go first (Runs.stop _ _ endTest _)).mono ?_,?_,?_⟩
      · simp [Answer.visits,empty] <;> omega
      · simpa [Answer.find,Answer.flag,empty] using found
      · intro v same
        simp [Answer.find,empty] at same
        simpa [same] using (And.intro cell which)

theorem run {I : List A → Ctrl F P → Prop} {M : A → F} {K : A → Ctrl F P → Prop}
    {tab : Table} {root cost : Nat} (a : Checked (sc:=sc) (u:=u) I M K tab root cost)
    {es : List A} (pre : I es (after sc x initialise)) :
    ∃ y, Runs sc u (program tab root) x y ((cost+2)*Answer.visits M es+3) ∧
      y.index flag=(Answer.find M es).flag ∧
      (∀ e, Answer.find M es=.hit e → y.field 1=M e ∧ K e y) := by
  obtain ⟨y,h,z,r⟩ := finished (x:=after sc x initialise) a pre
  have lead : Runs sc u (block initialise) x (after sc x initialise) 2 := straight _ _ _ _
  exact ⟨y,(lead.seq h).mono (by omega),z,r⟩

#print axioms run
end PortLaneOutputRun
