import PortLaneScanBody

/-! Glue the real root load and real matrix/stable advance command to
the scan loop. The selected state already contains a zero at ix65,
so the explicit reset preserves it. -/
namespace PortLaneDispatchDeadline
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
    (_openFlag : z.index flag=0) (enabled : z.index stopFlag=1)
    (next : f=0 → I z) :
    ∃ y, Runs sc u (body tab root) x y (cost+20) ∧ y.field 1=f ∧
      (f=0 → I y) ∧
      (f≠0 → y.index flag=2 ∧ y.index stopFlag=1 ∧
        y.value=z.value ∧ y.field=z.field ∧ y.result=z.result ∧ (∀ i,i≠flag → y.index i=z.index i)) := by
  have issued : Runs sc u (probe tab) (setI a 65 0) z cost := by rw [setSame 65 zero];exact issue
  let b := setI a 65 0
  have hb : Runs sc u (block [.lit 65 0]) a b 1 := straight _ _ _ _
  have choose : ¬test b (.le 83 65) := by
    simp [test,b,setI,put]
    omega
  by_cases no : f=0
  · have testZero : test z (.zero (.reg 1)) := value.trans no
    refine ⟨z,?_,value,(fun _ => next no),(fun h => (h no).elim)⟩
    unfold body
    exact (pick.seq (hb.seq (Runs.no choose (issued.seq (Runs.yes testZero (Runs.skip _ _ _) _)) _))).mono (by omega)
  · have hit : ¬test z (.zero (.reg 1)) := by intro e; exact no (value.symm.trans e)
    let y := setI z flag 2
    have store : Runs sc u (block [.lit flag 2]) z y 1 := straight _ _ _ _
    have mark : y.index flag=2 := by simp [y,setI,put]
    have hold : y.index stopFlag=1 := enabled
    refine ⟨y,?_,value,(fun h => (no h).elim),fun _ => ⟨mark,hold,rfl,rfl,rfl,?_⟩⟩
    · unfold body
      exact (pick.seq (hb.seq (Runs.no choose (issued.seq (Runs.no hit store skip)) _))).mono (by omega)
    · intro i ne
      exact PortChart.set_ne _ _ ne

#print axioms head
end PortLaneDispatchDeadline
