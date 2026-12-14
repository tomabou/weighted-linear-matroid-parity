import PortMaskLaunch
import PortCopyBatch
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The same charged transaction with the actual-card witness retained.
    Pin equality is proved at the point of update, not inferred from the
    coincidence of any two masks' contents. -/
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


open PortGauge.Trim (ptrs)
variable {D : Nat}

def Pinned (t : Table) (u : Input F P) (s : Store F) (x : Ctrl F P)
    (h : Harvest F P) (A J D : Nat) (y : Ctrl F P) : Prop :=
  ∃ a, Arrival t u s A J x a h ∧ ptrs a (physical u.n) J D h.board.new ∧ Still t u a y A

theorem runPinned (ok : h.Contact sc u)
    (sched : Schedule (lines u.m u.n) (physical u.n) v.log)
    (input : Prepared B.tab u b S v s x r q xs sched.record) (desk : q.desk=h.front.desk)
    (none : sched.record.inside=[]) (empty : cuts sched.record.start=[])
    (unused : sched.exchange.rows.length=0)
    (legal : u.Legal) (hc : 772+PortPeelSalary.minimum B.tab≤c) (deg : Nat)
    (link : Linked B ret front back reject resume (after (make B) (after pro pre)) more)
    (pc : x.pc=addr pre) (entry : Entry pro sc u x fuel (fun y=>Arrival B.tab u s A J x y h ∧
      ptrs y (physical u.n) J D h.board.new)) :
    ∃ y s₂ j pairs n,Complete B.tab u b S v s x r h A J s₂ j pairs resume y ∧
      Pinned B.tab u s x h A J D y ∧
      Segment (step (body B ret front back) sc u) x y n ∧
      n≤limit B fuel c deg u h v s s₂ j pairs := by
  obtain ⟨x₀,k,w,a,real,ptr⟩:=bridge link entry pc
  let x₁:=jump x₀ (addr (after pro pre))
  have got : Arrival B.tab u s A J x x₁ h:=real.move _
  have pin₁ : ptrs x₁ (physical u.n) J D h.board.new := ptr.move (fun _ _ _=>rfl)
  obtain ⟨L,g⟩:=got.strip
  obtain ⟨x₂,s₂,j,f,p,e⟩:=stage B ok sched (got.prepared input) desk none empty unused got.site got.window g
  obtain ⟨l,run,cap⟩:=segment link f rfl
  obtain ⟨pairs,y,n,done,pass,bound⟩:=execute ok legal hc deg link (p.relocate _) rfl
  have pos:= List.length_pos_iff.mpr p.ok.nonempty
  have len:=done.returned.rows.length_eq
  rw [List.length_map] at len
  refine ⟨y,s₂,j,pairs,_,⟨⟨x₁,_,L,got,g.order,done,done.keep (e.relocate _)⟩,
    p.ok.okay,by omega⟩,⟨x₁,got,pin₁,done.keep (e.relocate _)⟩,
    PortController.join (PortController.join w run) pass,?_⟩
  rw [g.order.length_eq] at cap
  unfold limit
  omega

theorem paidPinned (ok : h.Contact sc u)
    (sched : Schedule (lines u.m u.n) (physical u.n) v.log)
    (input : Prepared B.tab u b S v s x r q xs sched.record) (desk : q.desk=h.front.desk)
    (none : sched.record.inside=[]) (empty : cuts sched.record.start=[])
    (unused : sched.exchange.rows.length=0)
    (legal : u.Legal) (hc : minimum B≤c) (deg : Nat)
    (link : Linked B ret front back reject resume (after (make B) (after (leadingPass B.tab) pre)) more)
    (pc : x.pc=addr pre) (form : Form B.tab u A J x h.board.newGates)
    (free : Vacant (eval s) h.board.newGates) (left : rows.Perm h.board.X)
    (right : cols.Perm h.board.Y) (data : Arrays B.tab u x rows cols)
    (pin : ptrs x (physical u.n) J D h.board.new) :
    ∃ y s₂ j pairs n,Complete B.tab u b S v s x r h A J s₂ j pairs resume y ∧
      Pinned B.tab u s x h A J D y ∧
      Segment (step (body B ret front back) sc u) x y n ∧
      slack u h+n≤cost (diff (spent u.n (finalBook u v s s₂ h j pairs)) (spent u.n v))
        (tariff B c deg u.n) := by
  obtain ⟨y,s₂,j,pairs,n,w,proof,run,lim⟩:=runPinned ok sched input desk none empty unused legal
    (B:=B) (c:=pivotPrice B.tab) (Nat.le_refl _) deg link pc
    (PortTwin.Seed.segmentPins ok sched input desk form free left right data pin)
  have prior : Certified u.m u.n v:=⟨⟨sched⟩,s,input.resident.old⟩
  have small:=fit ok sched input desk none empty legal
  have q:=w.pay B (Nat.lt_of_lt_of_le legal.1 legal.2.1) hc deg prior small
  exact ⟨y,s₂,j,pairs,n,w,proof,run,Nat.le_trans (Nat.add_le_add (Nat.le_refl _) lim) q⟩

#print axioms runPinned
#print axioms paidPinned
end PortCopyWalk
