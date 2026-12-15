import WordClockCalendarFee
import WordPhaseOrdinaryTariff
namespace WordAudit.Clock.Bind
open WordRAM WordRAM.Native WordRAM.FieldCPU
open Lean.Grind ParityCode PortChart.Exit PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative.Source
open PortController (grand)
open FiveIndexCost (depth)
open FiveBound (width)
open PortBill (physical)
open Fine (missFee ordinary)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {k r w:Nat} {u:Input F P} {sc:Scalars P} {x y:Sheet F P} {g:Bill}
  {ls:List (Invoice F P)} {c:Cursor sc u} {L G:PortLedger.Record}
  {a:RollKernel.Recipe .rect (2*k) (4*k+1)} {v:Ready sc u x}

/-- Even an edit not invoking the clock can replenish the potential;
the exact same allowance covers this case. -/
theorem noService (a:RollKernel.Recipe .rect (2*k) (4*k+1))
    (step:Debit v L y G g) (track:Tracked u x L) (r w:Nat):
    clockBank a u (missFee u r w) y≤clockBank a u (missFee u r w) x+service a u r w:=by
  have z:=clockDebit (a:=a) (tax:=missFee u r w) step track (unitFee x)
  rw [unitSlots,Nat.mul_one] at z
  unfold service
  omega

theorem servicePhase (legal:u.Legal) (a:RollKernel.Recipe .rect (2*k) (4*k+1))
    (ls:List (Invoice F P)) (r w:Nat):
    clockBoundary a u (missFee u r w)+service a u r w*ls.length≤
      ordinary u r w*Native.slots ls+extras u ls*missFee u r w+full a u ls:=by
  have sz:=(WordAudit.sizes legal).2.1
  have pos:=(WordAudit.sizes legal).1
  have step:FieldCPU.inspect a u.n ≤ FieldCPU.rate a u.n:=by
    apply Nat.le_trans _ (Nat.le_add_left _ _)
    exact Nat.le_mul_of_pos_left _ (by omega)
  have h:service a u r w≤ordinary u r w+18*grand u*missFee u r w+
      (FieldCPU.rate a u.n+4*prep a u.n+clockPrice a u 0):=by
    unfold service ordinary clockPrice
    rw [Nat.mul_add (18*grand u),Nat.zero_add]
    omega
  have z:=Nat.mul_le_mul h (show ls.length≤Native.slots ls by unfold Native.slots;omega)
  rw [Nat.add_mul,Nat.add_mul (ordinary _ _ _),Nat.mul_right_comm (18*grand u)] at z
  unfold extras full clockBoundary
  rw [Nat.mul_add (36*grand u^2),Nat.add_mul (36*grand u^2),Nat.zero_add]
  omega

theorem phaseRate (legal:u.Legal) (ph:Phase c ls)
    (a:RollKernel.Recipe .rect (2*k) (4*k+1)):
    let G:=grand u
    let r:=blockCount G
    let w:=blockWidth G
    clockBoundary a u (missFee u r w)+service a u r w*ls.length≤
      900000000*(G*G*w*(depth (6*G)+1))+full a u ls ∧
      (full a u ls)^(2*k)≤(110*coeff a)^(2*k)*u.n^(5*k+1):=by
  dsimp only
  exact ⟨(servicePhase legal a ls _ _).trans
    (Nat.add_le_add_right (WordPhaseOrdinaryTariff.phase legal ph) _),fullPower legal ph a⟩
#print axioms phaseRate
#print axioms noService
end WordAudit.Clock.Bind
