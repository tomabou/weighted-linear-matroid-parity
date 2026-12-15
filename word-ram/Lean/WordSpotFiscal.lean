import WordHighBudget
import WordSpotCross
import WordSpotInvoke
namespace WordAudit.Clock.Agenda.Send
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
open Cycle (loc)
open Lean.Grind ParityCode FieldCPU ForestLine.Executable PortChart.Exit PortChart.Exit.RoundState.Rotor
open PortController (grand)
open StencilPort (header)
open Pane (address)
open Shelf (height cells lbuf rbuf)
open WordClockMin (task)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Vacant)
open Alarm (ReadyClock)
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {D N p n b f pc g h z i j k m R w K:Nat} {x:Sheet F P} {u:ParityCode.Input F P} {sc:Scalars P}
  {C:Codec F f} {I:InputROM b f} {prog:List Code} {σ τ υ δ:State b f} {H:File b}
  {name:Nat→Nat} {tab:TensorBlocks.Table}


open Low32
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (LowNext capped)
variable {t:Slots} {B:File b} {γ:State b f}

open RollCode (Tape pack)
open Spot (Cabinet Receivers kind high)
open Arena (liftTape)
variable {X:RollCode.Tape F} {control:Ctrl F P} {A:Virtual.Feed.Map}

open StencilRelink (Buffer)
open Virtual.Feed (Quoted rows)
open Consult.Track.Live (Panel)
open WordAudit.Clock.Agenda (shift)
variable {dec:Coord→Option Nat} {V:Store} {M:Nat→Int} {L U:Nat→Nat} {S:FiveStore.Store F}
  {stage w:Nat} {β:State b f}

open Consult.Track.Flow.Grow (Posted)
open StencilStartup (directory)
open PortBill (physical)
open FieldCPU.Gift.Restore (highWidth highRows)
variable {top:Nat} {Q:WordRAM.Native.Consult.Roster.Slots} {D₀:Nat→Nat}

open Consult.Track (Roots Pointers)
open Consult (Display Stops)
open RollKernel (Recipe)
open FiveBound
open WordAudit.Clock.Agenda (population)
variable {recipe:Recipe .rect (2*k) (4*k+1)} {weights:Ix b→Word b}
  {ret out hit exit d:Nat} {lane:Bool} {Z:RollCode.Tape F} {stock:File b}

open Consult.Track.Flow.Grow (History digits)
open Consult.Cross (Weak)
open Chrono Chrono.Tint
open Bias.Pay.Cycle (Rooted)
open WordOrbit.Address (axes)
variable {meet rise quiet mid:Nat} {J Y:File b}

open WordBootAuxCPU (atPC)
open Gift.Restore (Keeps)
open Consult.Track (Names unpack unpackedWeak)
open Consult.Track.Flow (Directed arc routedWeak)
open Consult.Cross (forkAt)
variable {front:List Code} {ex:FieldCPU.Joined.Exits} {alt p₁ q:Nat}

open WordOrbit WordRelative.Source WordAudit
open Spot.Tariff (mass factor)
open PortChart.Exit.Chronicle
open ParityGuard
variable {a:Sheet F P} {c:PortChart.Exit.RoundState.Rotor.Cursor sc u} {ls:List (Invoice F P)}


open Bias.Pay.Cycle (refreshFee addRows closeCount rawBill)
open Bias.Pay.Cycle.Spend (stageFee extraRows)
open Consult.Track (preFee)
open Consult.Track.Flow.Grow (baseAt)
variable {now y last:Sheet F P} {ready:Ready sc u y} {D₁ D₂:PortLedger.Record}
  {bs:List Bill} {ts:List (WordAudit.Tick F P)} {card:Invoice F P} {cap:Nat}

/-- This stage reserves its append and settlement space against the actual
remaining directed invoice edges, including any possible clock-origin append. -/
def quota (u:ParityCode.Input F P) (last:Sheet F P) (ls:List (Invoice F P)):=
  ((Raw.edges last ls).map Bias.Pay.Cycle.Spend.advance).sum + closeCount last (physical u.n)

def hardMax (u:ParityCode.Input F P):=2000*grand u+10

def Allocated (u:ParityCode.Input F P) (last:Sheet F P) (ls:List (Invoice F P)) (m:Nat):Prop:=
  m+quota u last ls≤940*grand u+2

theorem beginPhase (p:Phase c ls) (legal:u.Legal) (small:m≤46*grand u+2):
    Allocated u (contactAt c).x ls m:=(Bias.Pay.Cycle.Spend.fits p legal small).1

theorem Allocated.bound (a:Allocated u last ls m) (legal:u.Legal) (tab:TensorBlocks.Table):
    m+quota u last ls≤hardMax u ∧ m+quota u last ls≤baseAt tab u.n:=by
  have ⟨pos,l,_⟩:=WordAudit.sizes legal
  unfold Allocated at a
  unfold hardMax baseAt shift
  split <;> omega

theorem quotaStep (chain:Chain ready D₁ last D₂ bs ts ls) (start:card.tick.base=now):
    quota u last (card::ls)=Bias.Pay.Cycle.Spend.advance (now,y)+quota u last ls:=by
  simp only [quota,Raw.edges,Raw.root chain,start,List.map_cons,List.sum_cons,Nat.add_assoc]

theorem Allocated.advanceAcross (a:Allocated u last (card::ls) m)
    (chain:Chain ready D₁ last D₂ bs ts ls) (start:card.tick.base=now)
    (h:z≤m+1+addRows now y):
    Allocated u last ls z ∧ m+1+addRows now y≤hardMax u:=by
  unfold Allocated at *
  rw [quotaStep chain start] at a
  unfold Bias.Pay.Cycle.Spend.advance hardMax at *
  dsimp only at a
  omega

theorem Allocated.close (a:Allocated u last [] m):
    m+closeCount last (physical u.n)≤hardMax u:=by
  unfold Allocated quota at a
  simp only [Raw.edges,List.map_nil,List.sum_nil,Nat.zero_add] at a
  unfold hardMax
  omega

/-- Sender sorting, two probes, clock handoff or same-ancestor dispatch,
fresh high rows, and the single terminal copy. Field mutation and the
clock itself have separate debit functions. -/
def bill (r:Recipe .rect (2*k) (4*k+1)) (u:ParityCode.Input F P)
    (last:Sheet F P) (ls:List (Invoice F P)):=
  probeBill r u last ls + ((Raw.edges last ls).map (refreshFee u)).sum +
    (44+rawBill true last last (physical u.n) (highRows u) (highWidth u) (hardMax u)) +
    preFee u.n

theorem billStep (chain:Chain ready D₁ last D₂ bs ts ls) (start:card.tick.base=now):
    bill recipe u last (card::ls)=visit recipe u now+refreshFee u (now,y)+bill recipe u last ls:=by
  simp only [bill,probeBill,Raw.edges,Raw.root chain,start,List.map_cons,List.sum_cons]
  omega

theorem billEnd (r:Recipe .rect (2*k) (4*k+1)) (a:Allocated u last [] m) (legal:u.Legal):
    mountedCost r u last m + (terminalFee u last (hardMax u)+preFee u.n) ≤ bill r u last []:=by
  have h:=visit_upper (x:=last) r (show m≤baseAt r.tab u.n by have:=(a.bound legal r.tab).2;omega)
  simp only [bill,probeBill,Raw.edges,List.map_nil,List.sum_nil,Nat.zero_add,terminalFee]
  omega

def multiplier (r:Recipe .rect (2*k) (4*k+1)):=33*(factor r+3000000)+3500100000

theorem billPhase (r:Recipe .rect (2*k) (4*k+1)) (p:Phase c ls) (legal:u.Legal):
    bill r u (contactAt c).x ls≤multiplier r *
      (grand u*(grand u*(((grand u).sqrt+1)*((6*grand u).log2+2)))):=by
  have h:=probePhase r legal p
  have v:=(Bias.Pay.Cycle.Spend.stage p legal).1
  have ⟨pos,_,sz⟩:=WordAudit.sizes legal
  let g:=grand u
  let d:=(6*g).log2+2
  let w:=g.sqrt+1
  have bigger:g*(g*w)≤g*(g*(w*d)):=by
    simpa only [Nat.mul_assoc] using Nat.le_mul_of_pos_right (g*(g*w)) (show 0<d by unfold d;omega)
  have lo:g≤g*(g*w):=Nat.le_mul_of_pos_right _ (Nat.mul_pos pos (Nat.succ_pos _))
  have expense:preFee u.n≤100000*(g*(g*(w*d))):=by unfold preFee;unfold g at *;omega
  have cost:=v.trans (Nat.mul_le_mul_left 3500000000 bigger)
  change probeBill r u (contactAt c).x ls≤33*(factor r+3000000)*(g*(g*(w*d))) at h
  change bill r u (contactAt c).x ls≤multiplier r*(g*(g*(w*d)))
  unfold multiplier bill hardMax highRows highWidth
  rw [Nat.add_mul]
  unfold stageFee at cost
  omega

#print axioms billPhase
#print axioms Allocated.advanceAcross
end WordAudit.Clock.Agenda.Send
