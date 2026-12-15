import WordBootStitch
import WordRosterFlow

/-! Replace the bare positive-debt continuation in the common binary by
the fixed native roster-renewal instructions. Both branches still use
the same actual program. -/
namespace WordBootCycleCode
open WordRAM WordRAM.Native WordRAM.FieldCPU
open WordRAM.FieldCPU.Joined (Exits)
open WordRAM.FieldCPU.Repair.Reseat (bundle)
open WordRAM.Native.Low32.Salary.Roster (resume)
open WordRAM.FieldCPU.Gift (cycleAt landing prefixAt endPC)
open WordBootStitch (clockStart contactStart)
open RollKernel (Recipe)

set_option maxRecDepth 9000
set_option maxHeartbeats 1300000

def code {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (out : Exits)
    (start stop done hit : Nat) (init toContact back : List Code) :=
  cycleAt a.tab (contactStart a out start stop done hit init toContact) back

theorem clock_layout {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (out : Exits)
    (start stop done hit : Nat) (init toContact back : List Code) :
    ∃ tail, code a out start stop done hit init toContact back =
      bundle a (clockStart a out start stop init) done tail := by
  exact WordBootStitch.clock_layout a out start stop done hit
    (landing a.tab (contactStart a out start stop done hit init toContact)) init toContact (resume++back)

theorem shared_cold {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (out : Exits)
    (start stop done hit : Nat) (init toContact back : List Code) :
    let q := code a out start stop done hit init toContact back
    q = WordBootArranged.program a out start stop
      (init++q.drop (clockStart a out start stop init).length) := by
  exact WordBootStitch.shared_cold a out start stop done hit
    (landing a.tab (contactStart a out start stop done hit init toContact)) init toContact (resume++back)

theorem nativeEnd {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (out : Exits)
    (start stop done hit : Nat) (init toContact back : List Code) :
    let h := contactStart a out start stop done hit init toContact
    let q := code a out start stop done hit init toContact back
    q=(prefixAt a.tab h++resume)++back ∧ (prefixAt a.tab h++resume).length=endPC a.tab h := by
  intro h q
  refine ⟨Gift.cycleEq _ _ _,?_⟩
  simp only [List.length_append,Gift.prefixLen,endPC]
  rfl

#print axioms shared_cold
#print axioms nativeEnd
end WordBootCycleCode
