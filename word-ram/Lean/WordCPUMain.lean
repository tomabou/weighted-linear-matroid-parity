import WordCPUBareArm
import WordCPUStationMove

namespace WordAudit.Clock.Agenda.Send.High.Grid
open WordRAM Native Ordinary
open RollKernel (Recipe)
set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

theorem installed_release {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (d : Nat) :
    HasMarked a d := by
  apply releaseArm_receipt
  intro b p pc c word loc
  exact bareStationMove (d:=d) a (releaseArm a) (releaseArm_shape a)
    (releaseArm_dry a) word loc

/-- Deterministic weighted parity basis (or infeasibility), logarithmic
word width and a real exponent bound on the number of instructions. -/
theorem deterministic_word_ram (d : Nat) (ε : ℝ) (h : 0<ε) :
    EpsilonUniform d ε :=
  epsilon_from_marked d ε h (fun _ _ a _ => installed_release a d)

#print axioms installed_release
#print axioms deterministic_word_ram
end WordAudit.Clock.Agenda.Send.High.Grid

