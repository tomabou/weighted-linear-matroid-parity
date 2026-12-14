import PortIndexNode

/-! Select the actual immutable-index extract branch. 0 descends left
(with a continuation), 1 skips the node and moves right, 2 returns its
label and the right tail; there is no ghost comparison. -/
namespace PortIndexBranch
open Lean.Grind PortChart ParityCode ParityMachine
open FiveScanIndex (Tree same)
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false

def write (v : Nat) : Cmd := block [.lit 92 v]
def select : Cmd := equal 88 64 (equal 89 64 (write 1) (write 2)) (write 0)

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {x : Ctrl F P}

def mode (x : Ctrl F P) :=
  if x.index 88=x.index 64 then if x.index 89=x.index 64 then 1 else 2 else 0

theorem run :
    ∃ y, Runs sc u select x y 6 ∧ y.index 92=mode x ∧
      (∀ i, i≠92 → y.index i=x.index i) ∧ y.value=x.value ∧ y.field=x.field ∧ y.result=x.result := by
  have instrRun (v : Nat) : Runs sc u (write v) x (setI x 92 v) 1 := straight sc u x _
  have doRun : Runs sc u select x (setI x 92 (mode x)) 6 := by
    by_cases a : x.index 88=x.index 64
    · by_cases b : x.index 89=x.index 64
      · simp [mode,a,b]
        exact (Runs.eq a (Runs.eq b (instrRun 1) (write 2)) (write 0)).mono (by decide)
      · simp [mode,a,b]
        exact Runs.eq a (Runs.ne b (instrRun 2) (write 1)) (write 0)
    · simp [mode,a]
      exact (Runs.ne a (instrRun 0) (equal 89 64 (write 1) (write 2))).mono (by decide)
  refine ⟨_,doRun,by simp [setI,put],?_,rfl,rfl,rfl⟩
  intro i ne
  simp [setI,put,ne]

theorem physical (k e : Nat) (l : Tree Nat Nat)
    (fr : x.index 64=k+1) (lf : x.index 88=PortIndexNode.childWord k l)
    (it : x.index 89=e+1) :
    ∃ y, Runs sc u select x y 6 ∧
      y.index 92=(if same k l then if e=k then 1 else 2 else 0) ∧
      (∀ i, i≠92 → y.index i=x.index i) ∧ y.value=x.value ∧ y.field=x.field ∧ y.result=x.result := by
  obtain ⟨y,kern,a,b,c,d,e'⟩ := run (sc:=sc) (u:=u) (x:=x)
  refine ⟨y,kern,?_,b,c,d,e'⟩
  simpa [mode,fr,lf,it,PortIndexNode.childWord_exact] using a

#print axioms physical
end PortIndexBranch
