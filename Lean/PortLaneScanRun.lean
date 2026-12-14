import PortLaneProbeStep
import PortLaneWinner

/-! The outer scan has one fixed body. Flag 0 continues, 1 records an
empty tournament, and 2 records a real nonzero field entry. A frame
predicate supplies the concrete launch/heap ABI for each successive
row packet. Existence of that predicate is kept separate from this
loop's execution and exact linear packet charge. -/
namespace PortLaneScanRun
open Lean.Grind PortChart ParityCode ParityMachine
open TensorBlocks (Table)
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

def flag := 103
def stopFlag := 104
def probe (tab : Table) := PortLaneProbeStep.program tab 100 101
def body (tab : Table) (root : Nat) : Cmd :=
  PortLaneRoot.program root 100 101 ;;ₚ block [.lit 65 0] ;;ₚ
  fork (.le 83 65) (block [.lit flag 1])
    (probe tab ;;ₚ fork (.zero (.reg 1)) skip (block [.lit flag 2]))
def loop (tab : Table) (root : Nat) : Cmd := PortChart.loop (.le stopFlag flag) (body tab root)

variable {F P A : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {x : Ctrl F P}

inductive Answer (A : Type) where
  | none
  | hit (e : A)

def Answer.find (M : A → F) : List A → Answer A
  | [] => .none
  | e::es => if M e=0 then find M es else .hit e

def Answer.flag : Answer A → Nat
  | .none => 1
  | .hit _ => 2

structure Checked (I : List A → Ctrl F P → Prop) (M : A → F) (tab : Table) (root cost : Nat) where
  start : ∀ es x, I es x → x.index flag=0 ∧ x.index stopFlag=1
  empty : ∀ x, I [] x → ∃ y, Runs sc u (body tab root) x y cost ∧
    y.index flag=1 ∧ y.index stopFlag=1
  first : ∀ e es x, I (e::es) x → ∃ y,
    Runs sc u (body tab root) x y cost ∧ y.field 1=M e ∧
    (M e=0 → I es y) ∧ (M e≠0 → y.index flag=2 ∧ y.index stopFlag=1)

/-- Actual number of loop bodies, including one final empty-root
test only when there was no nonzero contact. -/
def Answer.visits (M : A → F) : List A → Nat
  | [] => 1
  | e::es => if M e=0 then 1+visits M es else 1

theorem visits_le (M : A → F) (es : List A) : Answer.visits M es≤es.length+1 := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    by_cases h : M e=0 <;> simp only [Answer.visits,h,ite_true,ite_false,List.length_cons] <;> omega

theorem finishedExact {I : List A → Ctrl F P → Prop} {M : A → F}
    {tab : Table} {root cost : Nat} (a : Checked (sc:=sc) (u:=u) I M tab root cost)
    {es : List A} (pre : I es x) :
    ∃ y, Runs sc u (loop tab root) x y ((cost+2)*Answer.visits M es+1) ∧
      y.index flag=(Answer.find M es).flag ∧
      (∀ e, Answer.find M es=.hit e → y.field 1=M e) := by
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
    · obtain ⟨found,limit⟩ := accept empty
      have endTest : test z (.le stopFlag flag) := by simp [test,found,limit]
      refine ⟨z,(Runs.again go first (Runs.stop _ _ endTest _)).mono ?_,?_,?_⟩
      · simp [Answer.visits,empty] <;> omega
      · simpa [Answer.find,Answer.flag,empty] using found
      · intro v same
        simp [Answer.find,empty] at same
        simpa [same] using cell

theorem finished {I : List A → Ctrl F P → Prop} {M : A → F}
    {tab : Table} {root cost : Nat} (a : Checked (sc:=sc) (u:=u) I M tab root cost)
    {es : List A} (pre : I es x) :
    ∃ y, Runs sc u (loop tab root) x y ((cost+2)*(es.length+1)+1) ∧
      y.index flag=(Answer.find M es).flag ∧
      (∀ e, Answer.find M es=.hit e → y.field 1=M e) := by
  induction es generalizing x with
  | nil =>
    obtain ⟨zero,one⟩ := a.start [] x pre
    have go : ¬test x (.le stopFlag flag) := by simp [test,zero,one]
    obtain ⟨y,h,mark,limit⟩ := a.empty x pre
    have done : test y (.le stopFlag flag) := by simp [test,mark,limit]
    refine ⟨y,(Runs.again go h (Runs.stop _ _ done _)).mono ?_,mark,?_⟩
    · simp
    · intro e no; cases no
  | cons e es ih =>
    obtain ⟨zero,one⟩ := a.start (e::es) x pre
    have go : ¬test x (.le stopFlag flag) := by simp [test,zero,one]
    obtain ⟨z,first,cell,cont,accept⟩ := a.first e es x pre
    by_cases empty : M e=0
    · obtain ⟨y,tr,mark,correct⟩ := ih (cont empty)
      refine ⟨y,(Runs.again go first tr).mono ?_,?_,?_⟩
      · simp only [List.length_cons,Nat.mul_succ]; omega
      · simpa [Answer.find,empty] using mark
      · simpa [Answer.find,empty] using correct
    · obtain ⟨found,limit⟩ := accept empty
      have endTest : test z (.le stopFlag flag) := by simp [test,found,limit]
      refine ⟨z,(Runs.again go first (Runs.stop _ _ endTest _)).mono ?_,?_,?_⟩
      · simp only [List.length_cons,Nat.mul_succ]; omega
      · simpa [Answer.find,Answer.flag,empty] using found
      · intro v same
        simp [Answer.find,empty] at same
        simpa [same] using cell

def initialise : List Atom := [.lit flag 0,.lit stopFlag 1]
def program (tab : Table) (root : Nat) : Cmd := block initialise ;;ₚ loop tab root

theorem initFrame {sc : Scalars P} (i : Nat) (l : i≠flag) (r : i≠stopFlag) :
    (after sc x initialise).index i=x.index i := by
  simp [initialise,after,act,setI,put,l,r]

theorem run {I : List A → Ctrl F P → Prop} {M : A → F}
    {tab : Table} {root cost : Nat} (a : Checked (sc:=sc) (u:=u) I M tab root cost)
    {es : List A} (pre : I es (after sc x initialise)) :
    ∃ y, Runs sc u (program tab root) x y ((cost+2)*(es.length+1)+3) ∧
      y.index flag=(Answer.find M es).flag ∧
      (∀ e, Answer.find M es=.hit e → y.field 1=M e) := by
  obtain ⟨y,h,z,r⟩ := finished (x:=after sc x initialise) a pre
  have lead : Runs sc u (block initialise) x (after sc x initialise) 2 := straight _ _ _ _
  exact ⟨y,(lead.seq h).mono (by omega),z,r⟩

theorem runExact {I : List A → Ctrl F P → Prop} {M : A → F}
    {tab : Table} {root cost : Nat} (a : Checked (sc:=sc) (u:=u) I M tab root cost)
    {es : List A} (pre : I es (after sc x initialise)) :
    ∃ y, Runs sc u (program tab root) x y ((cost+2)*Answer.visits M es+3) ∧
      y.index flag=(Answer.find M es).flag ∧
      (∀ e, Answer.find M es=.hit e → y.field 1=M e) := by
  obtain ⟨y,h,z,r⟩ := finishedExact (x:=after sc x initialise) a pre
  have lead : Runs sc u (block initialise) x (after sc x initialise) 2 := straight _ _ _ _
  exact ⟨y,(lead.seq h).mono (by omega),z,r⟩

#print axioms runExact
#print axioms run
#print axioms finished
end PortLaneScanRun
