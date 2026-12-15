import WordGaugePulseRate
import WordClockRestartBack

/- Plug the measured rearm charge into the scalar phase arithmetic.
   There are precisely two literal hops in addition to the component fees. -/
namespace WordRAM.FieldCPU.ContactSeed.Invoice
open Lean.Grind RollKernel
open PortBill (physical)
open WordAudit.Clock.Agenda.Send
open _root_.WordRAM.Native.Consult.Track.Flow
open _root_.WordRAM.FieldCPU.Restart (due outgoing)
open ParityCode ForestLine.Executable
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {b k : Nat}

theorem outgoingBound (T:TensorBlocks.Table) (legal:u.Legal) :
    outgoing T u ≤ repairs T 2 u.n:=by
  have r:=WordRAM.Native.Pane.Restart.quadraticBill legal
  unfold outgoing due repairs
  change 15+190*physical u.n+(postCount (physical u.n)+(heatCost T u.n+1))+
    WordRAM.Native.Pane.Restart.bill u+(259+132*physical u.n+1)≤_
  omega

theorem dueBound (T:TensorBlocks.Table) (legal:u.Legal) :
    due T u ≤ repairs T 2 u.n:=
  Nat.le_trans (Nat.le_add_right _ _) (outgoingBound T legal)

theorem phasePower (a:Recipe .rect (2*k) (4*k+1)) (d A:Nat) (hk:0<k) (legal:u.Legal):
    (High.time a A u.n+budget a d u.n+outgoing a.tab u)^(2*k)
      ≤ roundScale a d A 2^(2*k)*u.n^(5*k+1):=by
  have hn:0<u.n:=by obtain ⟨pos,h,_⟩:=WordAudit.sizes legal;unfold physical at h;omega
  exact (Nat.pow_le_pow_left (Nat.add_le_add_left (outgoingBound a.tab legal) _) _).trans
    (roundPower a d A 2 hk hn)

theorem phaseAddress (a:Recipe .rect (2*k) (4*k+1)) (d A size:Nat) (legal:u.Legal) (n:Nat):
    margin a d (n+High.space a A u.n) size u.n+due a.tab u ≤ n+advance a d A 2 size u.n:=by
  rw [←advance_eq]
  exact Nat.add_le_add_left (dueBound a.tab legal) _

theorem phaseBound (a:Recipe .rect (2*k) (4*k+1)) (d A size:Nat) (legal:u.Legal) (n:Nat):
    margin a d (n+High.space a A u.n) size u.n+due a.tab u
      ≤ n+advanceConst a d A 2 size*(u.n+2)^5:=by
  have hn:0<u.n:=by obtain ⟨pos,h,_⟩:=WordAudit.sizes legal;unfold physical at h;omega
  exact (phaseAddress a d A size legal n).trans (Nat.add_le_add_left (advanceBound a d A 2 size hn) _)

#print axioms phasePower
#print axioms phaseBound
end WordRAM.FieldCPU.ContactSeed.Invoice

