import WordClockService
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


/-- Address growth for any phase in which the calendar is ever used.
This bound concerns Small only and is not a runtime allowance. -/
theorem roomRate (legal:u.Legal) (ph:Phase c ls) (active:0<ls.length)
    (a:RollKernel.Recipe .rect (2*k) (4*k+1)):
    let G:=grand u
    let r:=blockCount G
    let w:=blockWidth G
    headroom a u r w≤3*(900000000*(G*G*w*(depth (6*G)+1))+Fine.allField a u ls)+32 ∧
      (Fine.allField a u ls)^(2*k)≤(116*coeff a)^(2*k)*u.n^(5*k+1):=by
  intro G r w
  have base:=WordPhaseOrdinaryTariff.phase legal ph
  have more:0<Native.slots ls:=by unfold Native.slots;omega
  have fees:=Nat.le_mul_of_pos_right (Fine.quote a u r w) more
  have eq:Fine.quote a u r w=ordinary u r w+6*grand u*Consult.bump a u:=by
    unfold Fine.quote ordinary Consult.rate
    rw [Nat.mul_add (6*grand u)]
    omega
  rw [eq,Nat.add_mul] at fees
  have e:=phaseRate legal ph a
  have paid:clockBoundary a u (missFee u r w)+service a u r w*ls.length≤
      900000000*(G*G*w*(depth (6*G)+1))+full a u ls:=e.1
  have less:=Nat.le_mul_of_pos_right (service a u r w) active
  change ordinary u r w*Native.slots ls+extras u ls*missFee u r w≤
      900000000*(G*G*w*(depth (6*G)+1)) at base
  refine ⟨?_,Fine.power legal ph a⟩
  unfold headroom Fine.allField
  rw [eq]
  omega

#print axioms roomRate
end WordAudit.Clock.Bind
