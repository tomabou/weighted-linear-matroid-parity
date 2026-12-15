import WordTurnRelease
namespace WordAudit.Clock.Agenda.Send.High
open Lean.Grind WordRAM WordRAM.Native WordRAM.FieldCPU
open ParityCode PortChart.Exit PortChart.Exit.RoundState.Rotor 
open WordOrbit WordRelative.Source
open PortController (grand)
open PortBill (physical)
open FiveBound (width)
open FiveIndexCost (depth)
open WordRAM.FieldCPU.Gift.Restore (highRows highWidth)
open Fine (missFee)
open RollKernel (Recipe)
open WordRAM.Native.Consult.Track.Flow.Fuse.Stage (wordCap wordPower constant)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {k n R C D t : Nat} {u:ParityCode.Input F P} {sc:Scalars P} {x y:Sheet F P} {g:Bill}
  {ls:List (Invoice F P)} {c:PortChart.Exit.RoundState.Rotor.Cursor sc u} {L G:PortLedger.Record}
  {a:Recipe .rect (2*k) (4*k+1)} {v:Ready sc u x}

open PortChart.Exit.Doorway.Resident (quotation)
open WordRAM.Native (eventSlots)
open WordRAM.Native.Consult.Track.Flow (turnBase)
open WordRAM.Native.Consult.Track.Flow.Fuse.Stage (unitCap)
variable {r:Invoice F P} {j:Nat}

theorem releaseWithRoles (a:Recipe .rect (2*k) (4*k+1)) (legal:u.Legal) (A:Nat)
    (paid:Debit v L y G g) (tr:Tracked u x L) (q:Pairs.Realized sc u x j r.tick):
    turnBase u.n+dispatch a u.n+2*(trade u+1)+release a u x y j r+20000*physical u.n+
      (A*(u.n*width u.n*logUnit u.n)+(A+1)*unitCap a u.n)*eventSlots r≤
      premium a u.n (surcharge a (2000000+A)) r:=by

  have t:=releaseCovered a legal (2000000+A) paid tr q
  have hn:0<u.n:=Nat.le_trans legal.1 legal.2.1
  have hw:=FiveBound.width_pos hn
  have hl:0<logUnit u.n:=by unfold logUnit;omega
  have ev:1≤eventSlots r:=by unfold eventSlots;omega
  have e:u.n≤u.n*width u.n*logUnit u.n*eventSlots r:=
    Nat.le_trans (Nat.le_mul_of_pos_right _ hw)
      (Nat.le_trans (Nat.le_mul_of_pos_right _ hl) (Nat.le_mul_of_pos_right _ ev))
  refine Nat.le_trans ?_ t
  simp only [Nat.add_mul]
  unfold physical
  rw [Nat.mul_assoc 2000000]
  omega

#print axioms releaseWithRoles
end WordAudit.Clock.Agenda.Send.High
