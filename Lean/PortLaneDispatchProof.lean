import PortLaneScanBody

/-! Glue the real root load and real matrix/stable advance command to
the scan loop. The selected state already contains a zero at ix65,
so the explicit reset preserves it. -/
namespace PortLaneDispatchProof
open Lean.Grind PortChart ParityCode ParityMachine
open PortLaneScanRun (body flag stopFlag probe)
open TensorBlocks (Table)
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {x a z : Ctrl F P}

theorem setSame (i : Nat) (known : a.index i=v) : setI a i v=a := by
  apply PortChart.ctrlEq
  · intro j
    by_cases e : j=i
    · subst j
      simp [setI,put,known]
    · exact PortChart.set_ne _ _ e
  all_goals rfl

theorem head {tab : Table} {root cost : Nat} (I : Ctrl F P → Prop) (f : F)
    (pick : Runs sc u (PortLaneRoot.program root 100 101) x a 14)
    (chosen : 0<a.index 83) (zero : a.index 65=0)
    (issue : Runs sc u (probe tab) a z cost) (value : z.field 1=f)
    (openFlag : z.index flag=0) (enabled : z.index stopFlag=1)
    (next : f=0 → I z) :
    ∃ y, Runs sc u (body tab root) x y (cost+20) ∧ y.field 1=f ∧
      (f=0 → I y) ∧ (f≠0 → y.index flag=2 ∧ y.index stopFlag=1) := by
  have issued : Runs sc u (probe tab) (setI a 65 0) z cost := by rw [setSame 65 zero];exact issue
  obtain ⟨y,h,eq,miss,hit,_⟩ := PortLaneScanBody.selected tab root pick chosen issued openFlag enabled
  have found : y.field 1=f := (congrFun eq 1).trans value
  exact ⟨y,h,found,(fun no => (miss (found.trans no)).symm ▸ next no),fun yes => hit (by simpa [found] using yes)⟩

#print axioms head
end PortLaneDispatchProof
