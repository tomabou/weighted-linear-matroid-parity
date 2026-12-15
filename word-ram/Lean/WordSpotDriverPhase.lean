import WordSpotFiscal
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
  {name:Nat → Nat} {tab:TensorBlocks.Table}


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
variable {dec:Coord → Option Nat} {V:Store} {M:Nat → Int} {L U:Nat → Nat} {S:FiveStore.Store F}
  {stage w:Nat} {β:State b f}

open Consult.Track.Flow.Grow (Posted)
open StencilStartup (directory)
open PortBill (physical)
open FieldCPU.Gift.Restore (highWidth highRows)
variable {top:Nat} {Q:WordRAM.Native.Consult.Roster.Slots} {D₀:Nat → Nat}

open Consult.Track (Roots Pointers)
open Consult (Display Stops)
open RollKernel (Recipe)
open FiveBound
open WordAudit.Clock.Agenda (population)
variable {recipe:Recipe .rect (2*k) (4*k+1)} {weights:Ix b → Word b}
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


open WordRelative (Safe)

open ParityPrice (Lex)
variable {s:Machine b f} {advanceCost:Invoice F P → Nat} {finalCost:Nat}
  {AtTick:Sheet F P → Machine b f → Nat → Nat → Prop} {Done:Sheet F P → Out b f → Nat → Prop}

/-- Additional charges are external operations, e.g. clock and field mutations.
The sender, price, label-count and terminal-copy charges are not external. -/
def purse (r:Recipe .rect (2*k) (4*k+1)) (u:ParityCode.Input F P)
    (last:Sheet F P) (ls:List (Invoice F P)) (extra:Invoice F P → Nat) (terminal:Nat):=
  bill r u last ls+(ls.map extra).sum+terminal

structure LocalOps (r:Recipe .rect (2*k) (4*k+1))
    (C:Codec F f) (I:InputROM b f) (prog:List Code) (sc:Scalars P) (u:ParityCode.Input F P)
    (AtTick:Sheet F P → Machine b f → Nat → Nat → Prop)
    (Done:Sheet F P → Out b f → Nat → Prop) (extra:Invoice F P → Nat) (terminal:Nat):Prop where
  tick:∀{x y:Sheet F P} {ok:Ready sc u x} {D E:PortLedger.Record}
    {cost:Bill} {event:WordAudit.Tick F P} {pay:Slip} {price:ParityPrice.Lex P}
    {s:Machine b f} {m n:Nat},
    let inv:Invoice F P:=⟨pay,event,price⟩
    let budget:=visit r u x+refreshFee u (x,y)+extra inv
    Enabled r.tab sc u x → Tracked u x D → 0<x.debt u → Safe sc u x → 
    ok.step=some y → Debit ok D y E cost → Issued u x cost D E event → Actual sc u x y cost pay → 
    reward D+2*pay.hide.length≤reward E → Flux x y cost price → 
    AtTick x s m n → m≤baseAt r.tab u.n → m+1+addRows x y≤hardMax u → Small b (n+budget) → 
    ∃t j l z,Run C I prog s (.step t) j ∧ AtTick y t l z ∧
      l≤m+1+addRows x y ∧ j≤budget ∧ z≤n+budget
  stop:∀{x:Sheet F P} {ok:Ready sc u x} {D:PortLedger.Record} {s:Machine b f} {m n:Nat},
    let budget:=mountedCost r u x m+(terminalFee u x (hardMax u)+preFee u.n)+terminal
    Enabled r.tab sc u x → Tracked u x D → ok.step=none → Contact x → AtTick x s m n → 
    m≤baseAt r.tab u.n → m+closeCount x (physical u.n)≤hardMax u → Small b (n+budget) → 
    ∃o j z,Run C I prog s o j ∧ Done x o z ∧ j≤budget ∧ z≤n+budget

theorem LocalOps.execute
    (ops:LocalOps recipe C I prog sc u AtTick Done advanceCost finalCost)
    (chain:Chain ready D₁ last D₂ bs ts ls)
    (en:Enabled recipe.tab sc u y) (tracked:Tracked u y D₁)
    (state:AtTick y s m n) (mem:Allocated u last ls m)
    (room:Small b (n+purse recipe u last ls advanceCost finalCost)):
    let total:=purse recipe u last ls advanceCost finalCost
    ∃o j z,Run C I prog s o j ∧ Done last o z ∧ j≤total ∧ z≤n+total:=by
  induction chain generalizing s m n with
  | @stop x a D off hit=>
    have h:=billEnd recipe mem en.legal
    have l:=Nat.le_trans (Nat.le_add_right _ _) (mem.bound en.legal recipe.tab).2
    unfold purse at room ⊢
    obtain ⟨o,j,z,run,d,i,f⟩:=ops.stop en tracked off hit state l mem.close (room.down (by omega))
    exact ⟨o,j,z,run,d,by omega,by omega⟩
  | @cons x a D y z E G cost bs event ts pay ls price step debit issue active fee flux rest ih=>
    let inv:Invoice F P:=⟨pay,event,price⟩
    let head:=visit recipe u x+refreshFee u (x,y)+advanceCost inv
    have fact:purse recipe u z (inv::ls) advanceCost finalCost=
        head+purse recipe u z ls advanceCost finalCost:=by
      unfold purse head
      have eq:inv.tick.base=x:=issue.whereAt
      rw [billStep rest eq,List.map_cons,List.sum_cons]
      omega
    rw [fact] at room ⊢
    have lim:=mem.advanceAcross rest issue.whereAt (Nat.le_refl _)
    have l:=Nat.le_trans (Nat.le_add_right _ _) (mem.bound en.legal recipe.tab).2
    obtain ⟨_,busy,safe,_⟩:=en.reached.authorized
    obtain ⟨t,j,k,n',run,st,le,q,cap⟩:=
      ops.tick en tracked busy safe step debit issue active fee flux state l lim.2
        (room.down (show n+head≤_ by omega))
    change j≤head at q
    change n'≤n+head at cap
    obtain ⟨o,i,e,ev,d,q',cap'⟩:=ih (en.move step) debit.next st
      (mem.advanceAcross rest issue.whereAt le).1 (room.down (by omega))
    exact ⟨o,_,e,run.append ev,d,by omega,by omega⟩

theorem LocalOps.onPhase
    (ops:LocalOps recipe C I prog sc u AtTick Done advanceCost finalCost)
    (ph:Phase c ls) (en:Enabled recipe.tab sc u c.x) (state:AtTick c.x s m n)
    (mem:m≤46*grand u+2)
    (room:Small b (n+purse recipe u (contactAt c).x ls advanceCost finalCost)):
    let total:=purse recipe u (contactAt c).x ls advanceCost finalCost
    ∃o j z,Run C I prog s o j ∧ Done (contactAt c).x o z ∧ j≤total ∧ z≤n+total:=by
  obtain ⟨D,E,bs,ts,tr,chain⟩:=ph.trace
  exact ops.execute chain en tr state (beginPhase ph en.legal mem) room

#print axioms LocalOps.onPhase
end WordAudit.Clock.Agenda.Send
