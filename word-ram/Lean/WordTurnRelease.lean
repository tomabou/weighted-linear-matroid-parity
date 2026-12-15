import WordReleaseActual
import WordTurnCover
import WordPriceOrigin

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

def releaseRate (a:Recipe .rect (2*k) (4*k+1)):=
  10000000+30000*FieldCPU.scale a

def release (a:Recipe .rect (2*k) (4*k+1)) (u:ParityCode.Input F P)
    (x y:Sheet F P) (j:Nat) (r:Invoice F P):=
  Schur.releaseFee a.tab u x j (width u.n) r.tick.children.length (highRows u) (highWidth u) +
  169 + 229*physical u.n + 409*y.book.cs.length + 2000*physical u.n

theorem releaseBound (a:Recipe .rect (2*k) (4*k+1)) (legal:u.Legal)
    (paid:Debit v L y G g) (tr:Tracked u x L) (q:Pairs.Realized sc u x j r.tick):
    release a u x y j r≤releaseRate a*(u.n*width u.n*logUnit u.n)*eventSlots r:=by
  have hn:0<u.n:=Nat.le_trans legal.1 legal.2.1
  have hw:=FiveBound.width_pos hn
  have hl:0<logUnit u.n:=by unfold logUnit;omega
  have ev:1≤eventSlots r:=by unfold eventSlots;omega
  let d:=u.n*width u.n*logUnit u.n*eventSlots r
  let m:=FieldCPU.scale a
  have np:u.n*eventSlots r≤d:=
    Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_right _ hw).trans (Nat.le_mul_of_pos_right _ hl))
  have nle:u.n≤d:=(Nat.le_mul_of_pos_right _ ev).trans np
  have wle:width u.n≤d:=((Nat.le_mul_of_pos_left _ hn).trans
    (Nat.le_mul_of_pos_right _ hl)).trans (Nat.le_mul_of_pos_right _ ev)
  have raw:= (FieldCPU.units a hn).2.2.2
  have rawBound:StencilRawRead.cost a.tab (width u.n)≤m*d:=
    (Nat.le_trans (Nat.le_succ _) raw).trans (Nat.mul_le_mul_left _ wle)
  have amp:PeelProbe.fee a.tab (width u.n)≤(m+4)*width u.n:=by
    unfold PeelProbe.fee m
    rw [Nat.add_mul];omega
  have count:(qtile u x j).units.length+1≤eventSlots r:=by
    rw [←q.unit]
    unfold eventSlots;omega
  have qrate:quotation a.tab (physical u.n) (width u.n) (qtile u x j).units.length≤
      25600*(m*d+4*d):=by
    have z:=Nat.mul_le_mul (Nat.mul_le_mul_left u.n count) amp
    have e:u.n*eventSlots r*((m+4)*width u.n)≤(m+4)*d:=by
      rw [show u.n*eventSlots r*((m+4)*width u.n)=(m+4)*(u.n*width u.n*eventSlots r) by ring]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hl))
    rw [Nat.add_mul m 4 d] at e
    have cap:=Nat.mul_le_mul_left 25600 (z.trans e)
    apply Nat.le_trans _ cap
    exact Nat.le_of_eq (by unfold quotation physical;ring)
  have e: r.tick.children.length≤eventSlots r:=by unfold eventSlots;omega
  have t:r.tick.children.length≤d:=e.trans ((Nat.le_mul_of_pos_left _ hn).trans np)
  have cid: u.n*r.tick.children.length≤d:=(Nat.mul_le_mul_left _ e).trans np
  have r₁: r.tick.children.length*Nest.fee (physical u.n)≤13000*d:=by
    rw [show r.tick.children.length*Nest.fee (physical u.n)=
      314*r.tick.children.length+11968*(u.n*r.tick.children.length) by unfold physical Nest.fee;ring]
    omega
  have r₂:32*u.n*(624+4800*r.tick.children.length)≤180000*d:=by
    rw [show 32*u.n*(624+4800*r.tick.children.length)=
      19968*u.n+153600*(u.n*r.tick.children.length) by ring];omega
  have l:=WordSize.tickets v tr
  have l':=WordSize.tickets paid.after paid.next
  have w:=slotsGrowth legal
  have b:=WordPhaseLog.grand_ge legal
  have rr:releaseRate a*(u.n*width u.n*logUnit u.n)*eventSlots r=10000000*d+30000*(m*d):=by
    unfold releaseRate d m;ring
  rw [rr]
  unfold release Schur.releaseFee Schur.openingCost Schur.hitPrice Schur.rawPrice Schur.price
    Schur.charge Nest.budget
  unfold physical at *
  omega

def surcharge (a:Recipe .rect (2*k) (4*k+1)) (A:Nat):=51200+(releaseRate a+A)

theorem releaseCovered (a:Recipe .rect (2*k) (4*k+1)) (legal:u.Legal) (A:Nat)
    (paid:Debit v L y G g) (tr:Tracked u x L) (q:Pairs.Realized sc u x j r.tick):
    turnBase u.n+dispatch a u.n+2*(trade u+1)+release a u x y j r+
      (A*(u.n*width u.n*logUnit u.n)+(A+1)*unitCap a u.n)*eventSlots r≤
      premium a u.n (surcharge a A) r:=by
  have p:=hotAt a legal (releaseRate a+A) r
  have b:=releaseBound a legal paid tr q
  rw [Nat.add_assoc (releaseRate a) A 1,Nat.add_mul (releaseRate a) A,
      Nat.add_mul (releaseRate a) (A+1),Nat.add_add_add_comm,Nat.add_mul,
      Nat.add_mul (releaseRate a*_)] at p
  unfold surcharge
  omega

#print axioms releaseCovered
end WordAudit.Clock.Agenda.Send.High
