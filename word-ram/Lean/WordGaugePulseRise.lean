import WordSpotFiscal
import WordGiftClose
import WordFieldBirthTariff
import WordFieldBirthBudget

namespace WordBootComputedArm
open Lean.Grind WordRAM Native Ordinary ParityCode
open WordRAM.FieldCPU.Gift.Restore (highWidth highRows)
open WordAudit.Clock.Agenda.Send (hardMax)
open WordGlobalWidth (room_up small_up)
open WordRenewRoom (cap)
set_option maxRecDepth 12000
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F]
  [IntModule P] [LE P] [DecidableLE P] [DecidableEq P] [Std.IsLinearOrder P]
  [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u:Input F P} {b W coldWords d:Nat}

theorem allocatedRise (legal:u.Legal) (bound:W≤(u.n+2)^d)
    (initial:Small coldWords 5000) (grow:WordGlobalWidth.bits coldWords d u.n≤b):
    Bias.Account.Rise.Room b (highWidth u) (cap u W) (highRows u) (hardMax u)
      (Bias.Account.Rise.priceAt u):=by
  have q:=(Bias.Account.Rise.roomAt legal bound initial).1
  exact ⟨⟨room_up q.full grow,room_up q.split grow,small_up q.cap grow,q.tariff⟩,
    room_up q.long grow,q.all⟩

#print axioms allocatedRise
end WordBootComputedArm

