import PortStripsChoice
import PortAtlasLoop
import PortCuePressSweep
namespace PortStrips
open PortWorld
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key Word
open PortBill (physical)
open PortRecordBank (Trees)
open PortScanArena (Arena Protected mark)
open TensorBlocks (Table)
open StencilPort (header)
set_option maxHeartbeats 2600000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd} {prior : Request t price D x}
open PortRoster (Roster)
open ForestLine.Executable (Desk Frontline)
open PortClip (Circuit noted pending)
open BoardCalendar (Log)
open PortChart.Exit (Books)
open PortChart.Exit.Sweeper (Clear)
open PortPulse (Archive)
open PortPivot (Bid)
open FiveStore (Store)
open PortLedger (Record)
open PortRole (Words)
open PortRefresh (Plan Prices)
open PortScanTariff (packet)
open PortLaunch.Records (ptr)
open ParityGuard (Closed)
variable {u : Input F P} {R : Nat} {r : Roster} {a : Desk F P} {d : Bid}
  {z₀ : Record} {q : Log F P} {sc : Scalars P}
  {L : Type} {A : L→Nat→F} {rs : List L} {E xs : List Nat} {f : Frontline F P}
  {v : PortPrefix.Book F P} {s : Store F} {S : Labels} {w : Books P} {archive : Archive}


open PortRefresh (Filled)
open PortDeadlineMerge (key)
open PortRole (bank)
open PortZero (post)
variable {i j : Nat}

open PortOrder (contact Branch)
open PortClockShift (pair Stable)
open PortChart.Replay (jumped hop hopRun)
open PortClip (capture)

open BoardCalendar (Sample)
open PortLedger (UniqueIn)
open ParityPrice (Lex)
open PortRefresh (task period)
variable {δ : Lex P}

open PortAtlas (Cycle Page Tail amount weight extendMore appendStep)
open PortCue (Invoiced SettledLedger ActiveClaims)
open PortBill (lines)
open PortPulse (wakeAt)
open PortClockShift (pair)
open PortPrefix (spent diff Certified Extends size)
open PortRisenCalendar (nextGrowth sameStock exactStep)
open PortOuterDebit (put)
open FiveScanOuter (Chain Step Snapshot)
variable {c b : Cycle F P} {prev cur later : PortPrefix.Book F P}


def Claims (c : Cycle F P) := ActiveClaims c.desk c.line.mark
  (c.ledger.log.edits.foldl FiveStoreLayout.record FiveStoreLayout.empty)

structure Pending (t : Table) (D : Job F P) (R : Nat) (d : Bid) (S : Labels)
    (s : Store F) (x : Ctrl F P) (r : Roster) (A : L→Nat→F) (rs : List L) (E : List Nat)
    (c : Cycle F P) : Prop where
  state : State t D.u R d S c.ledger s x r c.log c.pool c.archive D.sc A rs E c.line c.purse (c.now D)
  clear : Clear c.line
  owns : Claims c
  invoice : Nonempty (Invoiced D.u c.ledger (c.now D))

structure Done (t : Table) (D : Job F P) (R : Nat) (d : Bid) (S : Labels)
    (s : Store F) (x : Ctrl F P) (r : Roster) (A : L→Nat→F) (rs : List L) (E : List Nat)
    (c : Cycle F P) : Prop where
  state : State t D.u R d S c.ledger s x r c.log c.pool c.archive D.sc A rs E c.line c.purse (c.old D)
  clear : Clear c.line
  owns : Claims c
  stable : Nonempty (SettledLedger D.u c.ledger (c.old D))

structure Decision (t : Table) (D : Job F P) (R : Nat) (d : Bid) (S : Labels)
    (s : Store F) (x : Ctrl F P) (r : Roster) (A : L→Nat→F) (rs : List L) (E : List Nat)
    (c : Cycle F P) (i j : Nat) : Prop where
  atHit : Tagged t D.u R d S c.ledger s x r c.log c.pool c.archive D.sc A rs E c.line c.purse (c.now D) i j
  clear : Clear c.line
  owns : Claims c
  invoice : Nonempty (Invoiced D.u c.ledger (c.now D))

theorem Pending.advance (h : Pending t D R d S s x r A rs E c) (wide : 128≤header t) :
    ∃ y i j δ,Runs D.sc D.u (select t) x y (fee t D.u.n (FiveScan.reads h.state.page.shot.task)) ∧
      0≤δ ∧ h.state.page.timed D.sc=some δ ∧
      Decision t D R d S s y r A rs E (c.advance δ) i j := by
  obtain ⟨y,i,j,δ,k,p,q,_,f⟩ := h.state.next D wide (PortRefresh.pendingSize h.state.circuit)
  exact ⟨y,i,j,δ,k,p,q,f,h.clear.shift δ,ActiveClaims.shift h.owns δ,h.invoice⟩

theorem free {z₁ : Record} (h : Invoiced u v z₀) (step : PortClip.Renew u v z₀ z₁)
    (valid : PortLedger.Valid (lines u.m u.n) z₁)
    (actual : PortFreshPairs.demand z₁=PortFreshPairs.demand z₀)
    (same : z₁.start=z₀.start) :
    Nonempty (SettledLedger u v z₁) := by
  have grow : PortLedger.created z₀≤PortLedger.created z₁ := by
    have := step.sameParent
    unfold PortFreshPairs.demand at actual
    omega
  have old : PortCue.FreeTail h.ledger := by
    unfold PortCue.FreeTail
    rw [h.slot.receipt.split,←h.slot.where0,List.drop_length_add_append]
    exact h.slot.receipt.empty
  have start := same.trans (congrArg PortLedger.Record.start h.record).symm
  have born := Nat.le_trans (Nat.le_of_eq (congrArg PortLedger.created h.record)) grow
  have growth : PortBirth.Grow h.ledger.record z₁ := by rw [h.record];exact step.grow
  exact ⟨⟨PortBirth.rebind h.ledger valid start born growth,rfl,old.rebind valid start born growth⟩⟩

theorem Decision.settled (h : Decision t D R d S s x r A rs E c i j)
    (no : c.desk.meet=none) (disc : c.desk.discover=some (i,j)) :
    Nonempty (SettledLedger D.u c.ledger ((c.wake i j).old D)) := by
  have next : c.line.next=some (c.line.rising i j) := by
    change c.line.desk.meet=none at no
    change c.line.desk.discover=some (i,j) at disc
    simp [Frontline.next,no,disc]
  have act := h.atHit.circuit
  obtain ⟨_,charge⟩ := act.names.progress act.phase h.clear next
  change c.line.desk.meet=none at no
  change c.line.desk.discover=some (i,j) at disc
  rw [PortPulse.receipt,no,disc] at charge
  obtain ⟨invoice⟩ := h.invoice
  have due := charge.due
  rw [no] at due
  exact free invoice (charge.renew act.linked) charge.after due rfl

#print axioms Pending.advance
#print axioms Decision.settled
end PortStrips
