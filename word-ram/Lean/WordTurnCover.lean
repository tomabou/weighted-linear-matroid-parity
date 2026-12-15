import WordTurnNumeric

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

open WordRAM.Native.Consult.Track.Flow (turnBase)
open WordRAM.Native.Consult.Track.Flow.Fuse.Stage (unitCap)
open WordRAM.Native (eventSlots)

def dispatch (a:Recipe .rect (2*k) (4*k+1)) (n:Nat):=
  let N:=physical n
  let w:=width n
  let rate:=12000+195*(2*N).log2+2*(StencilShearLoop.factor a.tab*w)
  1+(316+N*(76+rate))+420+10

def trade (u:ParityCode.Input F P):=4+highRows u*((4+physical u.n*(32+3))+3)

theorem premiumAt (a:Recipe .rect (2*k) (4*k+1)) (legal:u.Legal)
    (A:Nat) (r:Invoice F P):
    turnBase u.n+dispatch a u.n+
    (A*(u.n*width u.n*logUnit u.n)+(A+1)*unitCap a u.n)*eventSlots r≤premium a u.n A r:=by
  have h:turnBase u.n+dispatch a u.n+A*(u.n*width u.n*logUnit u.n)≤tax a u.n A r:=by
    have q:=withSlack a legal A r
    dsimp only [dispatch] at *
    omega
  have m:1≤eventSlots r:=by unfold eventSlots;omega
  have c:=Nat.mul_le_mul_right (eventSlots r) h
  rw [Nat.add_mul] at c
  unfold premium
  rw [Nat.add_mul,Nat.add_mul (tax _ _ _ _)]
  have e:=Nat.le_mul_of_pos_right (turnBase u.n+dispatch a u.n) m
  omega

theorem turnCovered (a:Recipe .rect (2*k) (4*k+1)) (legal:u.Legal)
    (A:Nat) (r:Invoice F P):turnBase u.n≤premium a u.n A r:=by
  have:=premiumAt a legal A r;omega

theorem slotsGrowth (legal:u.Legal):highRows u≤2*width u.n ∧ highWidth u≤2*width u.n:=
  ⟨(blockDims (WordAudit.sizes legal).1).2.1.trans (growth legal).1,(growth legal).1⟩

theorem swapBound (legal:u.Legal):
    2*(trade u+1)≤51200*(u.n*width u.n*logUnit u.n):=by
  have hn:0<u.n:=Nat.le_trans legal.1 legal.2.1
  have hw:=FiveBound.width_pos hn
  have hl:0<logUnit u.n:=by unfold logUnit;omega
  have h:=Nat.mul_le_mul (slotsGrowth legal).1
    (show 4+physical u.n*(32+3)+3≤2300*u.n by unfold physical;omega)
  rw [show 2*width u.n*(2300*u.n)=4600*(u.n*width u.n) by ring] at h
  have p:=Nat.le_mul_of_pos_right (u.n*width u.n) hl
  have s:=Nat.mul_pos hn hw
  unfold trade
  omega

theorem hotAt (a:Recipe .rect (2*k) (4*k+1)) (legal:u.Legal)
    (A:Nat) (r:Invoice F P):
    turnBase u.n+dispatch a u.n+2*(trade u+1)+
      (A*(u.n*width u.n*logUnit u.n)+(A+1)*unitCap a u.n)*eventSlots r≤
      premium a u.n (51200+A) r:=by
  have e:=premiumAt a legal (51200+A) r
  rw [Nat.add_assoc 51200 A 1,Nat.add_mul 51200,Nat.add_mul 51200 (A+1),
      Nat.add_add_add_comm,Nat.add_mul] at e
  have m:1≤eventSlots r:=by unfold eventSlots;omega
  have f:=Nat.le_mul_of_pos_right
    (51200*(u.n*width u.n*logUnit u.n)+51200*unitCap a u.n) m
  have t:=swapBound legal
  omega

#print axioms hotAt
end WordAudit.Clock.Agenda.Send.High
