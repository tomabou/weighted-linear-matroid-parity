import WordBootCycleCode
import WordRosterQueue

/-! Link the measured renewal coda, including the old-price Gram table
compaction, in the same fixed binary as the cold prefix and clock. -/
namespace WordBootQueueCode
open WordRAM WordRAM.Native WordRAM.FieldCPU
open WordRAM.FieldCPU.Joined (Exits)
open WordRAM.FieldCPU.Repair.Reseat (bundle)
open WordRAM.Native.Low32.Salary.Roster (rollAt)
open WordRAM.FieldCPU.Gift (queued highFront endPC)
open WordBootStitch (clockStart contactStart)
open RollKernel (Recipe)

set_option maxRecDepth 8500
set_option maxHeartbeats 1050000

def code {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (out : Exits)
    (start stop done hit : Nat) (init toContact back : List Code) :=
  queued a.tab (contactStart a out start stop done hit init toContact) back

theorem clock_layout {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (out : Exits)
    (start stop done hit : Nat) (init toContact back : List Code) :
    ∃ tail, code a out start stop done hit init toContact back =
      bundle a (clockStart a out start stop init) done tail :=
  WordBootCycleCode.clock_layout a out start stop done hit init toContact
    (rollAt (endPC a.tab (contactStart a out start stop done hit init toContact))++back)

theorem shared_cold {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (out : Exits)
    (start stop done hit : Nat) (init toContact back : List Code) :
    let q := code a out start stop done hit init toContact back
    q = WordBootArranged.program a out start stop
      (init++q.drop (clockStart a out start stop init).length) :=
  WordBootCycleCode.shared_cold a out start stop done hit init toContact
    (rollAt (endPC a.tab (contactStart a out start stop done hit init toContact))++back)

theorem resumeHigh {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (out : Exits)
    (start stop done hit : Nat) (init toContact back : List Code) :
    let front := contactStart a out start stop done hit init toContact
    let q := code a out start stop done hit init toContact back
    q=highFront a.tab front++back ∧ (highFront a.tab front).length=endPC a.tab front+16 :=
  ⟨Gift.highEq _ _ _,Gift.highPC _ _⟩

#print axioms shared_cold
#print axioms resumeHigh
end WordBootQueueCode
