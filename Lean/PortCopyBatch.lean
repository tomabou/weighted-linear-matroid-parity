import PortCopyInvoice
import PortNative
/-! The fixed simultaneous primitive, including the actual first peel
and charged second peel. Its remaining input is only a physical layout
and raw arrays, not the old matching, extended matching, or a free
post-state witness. -/
namespace PortCopyWalk
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortLedger (Record Valid Local history Outside UniqueIn names absorbed expanded created)
open PortTrace (slots rankSlot Schedule Ticket reservations)
open PortBill (lines physical)
open PortPrefix (Book Extends size Certified spent diff)
open PortPivotBook (held)
open PortTwin (ops Output)
open PortBirth (Grow)
open ParityPeelPass (Gate)
open ParityInstall (Tags)
open FiveStore (Store eval)
open FiveStoreBudget (tick adds)
open TensorBlocks (Table)
set_option maxHeartbeats 1000000
set_option maxRecDepth 4200
set_option linter.unusedSectionVars false

variable {F P : Type} {u : Input F P} {t : Table} {x y : Ctrl F P}
    {N M A J E k i j n d g : Nat} {ps : List (Gate Nat)} {p : Gate Nat}
    {a : Tags Nat} {m : Nat→Nat} {s s₁ s₂ : Store F} {l : Nat}
    {v : Book F P} {z : Record}
open PortChart.Exit (Harvest Books)
open PortChart (Labels Runs Cmd queueBase extent positions)
open PortWalkPath (Prepared)
open PortRoster (Roster)
open PortPivot (Bid)
open PortLedger (cuts)
open ForestLine.Executable (Proposal Shelf)
open BoardCalendar (Log)
open ParityLayout (dr dc)
variable [Field F] [DecidableEq F] [IntModule P] [DecidableEq P] [LE P] [DecidableLE P]
  [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {r : Roster} {h : Harvest F P} {sc : Scalars P} {S : Labels}
  {b : Bid} {q : Log F P} {xs : List Nat}
open PortCopyRoster (replay Window)
open PortCopyLedger (assign book)
open PortTwin (Site Built)
open PortRawPath (Resident Cut)
open StencilClipSpec (agrees)
open RollKernel (Recipe)
open PortGauge.Deck (Saved)

variable {w : Ctrl F P} {c deg : Nat}

open PortGauge.Reroll (control)
open PortGauge.Deck (key)
open PortCopyContact (Ready log)
open PortRoster.Roles (Wide)
open PortRoster (bounds regions)
open PeelArray (Block)
variable {L : List Nat}

open PortChart (addr)
open PortController (step)
open PortDispatchLedger (body)
open PortRosterPath (Linked)
open PortReplayAt (place)
open PortPrefix (tab)
open PortResidual (tariff)
open PortBill (cost)
open StencilPivotQueue (Pairs)
open PortPivotSeries (store)
open PortRoster.Picks (selected)
variable {B : Recipe .rect (2*l) (4*l+1)}
    {ret reject resume : Nat} {front back pre more : Program} {pro : Cmd}
    {pairs : Pairs}

open PortChart.Exit (rack pivotPositions)
open PortChart.SlotReplay (view)
open PortSlotBijection (Disjoint slot)
open ParityPeelMixed (pad)
open PortRosterTransaction (charge)
open PortReplayRun (Spool)
open StencilPort (header)
open PortRawPath (Returned executeTracked)
variable {start : Ctrl F P}

open PortTwin.Seed (Arrival leadingPass)
open PortCopyLedger (book)
variable {Z : Ctrl F P} {fuel : Nat}

open PortDispatchLedger (kernel)
open PortFuel (prices)
open PortBill (rent)
open FiveBound (width)
open PhaseMachine (Bill)
open PortPeelAttach (add raise)
variable {R K : Nat} {bs : Bill}

open PortTwin.Seed (Form Arrays)
open PortTwin (Vacant)
variable {rows cols : List Nat}


abbrev finalBook (u : Input F P) (v : Book F P) (s s₂ : Store F)
    (h : Harvest F P) (j : Nat) (pairs : Pairs) :=
  updated u (log v s h j) s₂ pairs

theorem Complete.progress (a : Complete t u b S v s x r h A J s₂ j pairs resume y) :
    let f:=finalBook u v s s₂ h j pairs
    size v<size f ∧ Certified u.m u.n f ∧ Extends v f := by
  intro f
  obtain ⟨x₁,x₂,L,got,_,done,_⟩:=a.core
  have ext : Extends v (log v s h j) ∧ size (log v s h j)=size v+2*h.board.newGates.length :=
    PortCopyLedger.changes v s (h.board.tags h.board.matching) h.board.matching h.board.newGates j
  have pos:=a.active
  have inc : size f=size (log v s h j)+pairs.length :=
    (PortPivotSeries.extension _ _ done.returned.legal).2
  have fst:=ext.1
  have snd:=done.extension
  refine ⟨by omega,done.valid,fst.same.trans snd.same,?_,?_,?_,?_⟩
  · exact fst.edits.trans snd.edits
  · exact fst.reads.trans snd.reads
  · exact fst.outer.trans snd.outer
  exact fst.inner.trans snd.inner

theorem paid (ok : h.Contact sc u)
    (sched : Schedule (lines u.m u.n) (physical u.n) v.log)
    (input : Prepared B.tab u b S v s x r q xs sched.record) (desk : q.desk=h.front.desk)
    (none : sched.record.inside=[]) (empty : cuts sched.record.start=[])
    (unused : sched.exchange.rows.length=0)
    (legal : u.Legal) (hc : minimum B≤c) (deg : Nat)
    (link : Linked B ret front back reject resume (after (make B) (after (leadingPass B.tab) pre)) more)
    (pc : x.pc=addr pre) (form : Form B.tab u A J x h.board.newGates)
    (free : Vacant (eval s) h.board.newGates) (left : rows.Perm h.board.X)
    (right : cols.Perm h.board.Y) (data : Arrays B.tab u x rows cols) :
    ∃ y s₂ j pairs n,Complete B.tab u b S v s x r h A J s₂ j pairs resume y ∧
      Segment (step (body B ret front back) sc u) x y n ∧
      slack u h+n≤cost (diff (spent u.n (finalBook u v s s₂ h j pairs)) (spent u.n v))
        (tariff B c deg u.n) := by
  obtain ⟨y,s₂,j,pairs,n,w,run,lim⟩:=runWith ok sched input desk none empty unused legal
    (B:=B) (c:=pivotPrice B.tab) (Nat.le_refl _) deg link pc
    (PortTwin.Seed.segment ok sched input desk form free left right data)
  have prior : Certified u.m u.n v:=⟨⟨sched⟩,s,input.resident.old⟩
  have small:=fit ok sched input desk none empty legal
  have q:=w.pay B (Nat.lt_of_lt_of_le legal.1 legal.2.1) hc deg prior small
  exact ⟨y,s₂,j,pairs,n,w,run,Nat.le_trans (Nat.add_le_add (Nat.le_refl _) lim) q⟩

theorem embedded (p : Complete B.tab u b S v s x r h A J s₂ j pairs resume y)
    (go : Segment (step (body B ret front back) sc u) x y n)
    (cap : n≤cost (diff (spent u.n (finalBook u v s s₂ h j pairs)) (spent u.n v))
        (tariff B c deg u.n)) {post : Ctrl F P → Prop} (done : post y) :
    let f:=finalBook u v s s₂ h j pairs
    size v<size f ∧ PortNative.Step B ret front back sc u c deg v f
      (diff (spent u.n f) (spent u.n v)) x post := by
  obtain ⟨grow,ok,ext⟩:=p.progress
  exact ⟨grow,.embedded ok ext go cap done⟩

#print axioms Complete.progress
#print axioms paid
#print axioms embedded
end PortCopyWalk
