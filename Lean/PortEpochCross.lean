import PortEpochPinned
import PortEpochPins
import PortEpochFlex
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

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

open RollRoute (reserve)

open PortEpoch (Account)
theorem paidEpoch (ok : h.Contact sc u)
    (ap : Aperture u h) (room : Headroom u v h) (prev : Account u.n v)
    (input : Prepared B.tab u b S v s x r q xs z) (desk : q.desk=h.front.desk)
    (legal : u.Legal) (hc : minimum B≤c) (deg : Nat)
    (link : Linked B ret front back reject resume (after (make B) (after (leadingPass B.tab) pre)) more)
    (pc : x.pc=addr pre) (form : Form B.tab u A J x h.board.newGates)
    (free : Vacant (eval s) h.board.newGates) (left : rows.Perm h.board.X)
    (right : cols.Perm h.board.Y) (data : Arrays B.tab u x rows cols)
    (pin : ptrs x (physical u.n) J D h.board.new) :
    ∃ y s₂ j pairs n,EpochComplete B.tab u b S v s x r h A J s₂ j pairs resume y ∧
      Pinned B.tab u s x h A J D y ∧
      x.index (header B.tab+1)≤y.index (header B.tab+1) ∧
      Segment (step (body B ret front back) sc u) x y n ∧
      slack u h+n≤cost (diff (spent u.n (finalBook u v s s₂ h j pairs)) (spent u.n v))
        (tariff B c deg u.n) := by
  obtain ⟨y,s₂,j,pairs,n,w,proof,growth,run,lim⟩:=runRepeated ok ap room prev input desk legal
    (B:=B) (c:=pivotPrice B.tab) (Nat.le_refl _) deg link pc
    (PortTwin.Seed.segmentEpoch ok ap input desk form free left right data pin)
  have q:=w.pay B (Nat.lt_of_lt_of_le legal.1 legal.2.1) hc deg prev ap.fit
  exact ⟨y,s₂,j,pairs,n,w,proof,growth,run,Nat.le_trans (Nat.add_le_add (Nat.le_refl _) lim) q⟩



#print axioms paidEpoch
end PortCopyWalk

namespace PortTwin
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live Returned)
open PortGauge.Deck (Gap Guard Anchor Saved Changes Still Focus Source Copy key steer steerFee)
open StencilGaugeLane (flags)
open ParityPeelPass (Gate)
open ParityInstall (Tags write build)
open PortChart.Replay (Untouched)
set_option maxHeartbeats 1900000
set_option maxRecDepth 6300
set_option linter.unusedSectionVars false

variable {F P : Type} {u : Input F P} {t : Table} {x y z : Ctrl F P}
    {N M A J E k i j n : Nat} {ps : List (Gate Nat)} {p : Gate Nat}
    {a : Tags Nat} {m : Nat→Nat} {s s₁ s₂ : Store F} {l : Nat}
    {col rev : Bool}


namespace Masks
open PortChart.Exit (Harvest Books)
open ForestLine.Executable (Desk Proposal)
open PortGauge.Reroll (control)
open PortTwin.Seed (scratch)
open PortClipVacant (Pair Zero)
variable {h : Harvest F P} {w : Books P} {v b d r T U B Z H D N₀ W Q : Nat}
  {keys L X Y : List Nat} {g : Nat→Bool}
open PortRoster (Roster Encoded Shows Slot)
variable {r₀ : Roster} {T₀ : Nat}
open PortChart.Replay (hop jumped hopRun)

variable {E₀ : Nat}
variable {freshen : Bool} {p₀ : Nat×Nat}
variable {J' D' J₁ D₁ : Nat} {f : Nat→Gate Nat}
open PortGauge.Trim (Placement Words)
open ParityPrice (Lex)
variable {reg : PortGauge.Trim.Region} {chart : Proposal F (Lex P)}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
open PortChart (Labels)
open PortPivot (Bid)
open PortPrefix (Book)
open PortLedger (Record)
open PortWalkPath (Prepared)
open BoardCalendar (Log)
open PortBill (lines)
open PortTrace (Schedule)
variable {q : Log F P} {e : Record} {S : Labels} {v₀ : Book F P}
  {q₀ : Bid} {pool : List Nat}
open PortGauge.Trim
open PeelArray (Block)
open PortRoster.Picks (selected)

open PortChart.Exit (rack reserve graph roster)
open ParityLayout (dr dc)
open ForestLine.Executable (Shelf)

open PortRoster.Picks (paint)
open PortController (step)
open PortDispatchLedger (body)
open PortRosterPath (Linked)
open PortChart (addr)
open PortCopyWalk (make limit EpochComplete Pinned finalBook)
variable {B₀ : Recipe .rect (2*l) (4*l+1)}
    {ret reject resume root : Nat} {front back pre more : Program} {pro : Cmd}




theorem crossEpoch (ok : h.Contact sc u)
    (ap : PortCopyWalk.Aperture u h) (room : PortCopyWalk.Headroom u v₀ h)
    (prev : PortEpoch.Account u.n v₀)
    (input : Prepared B₀.tab u q₀ S v₀ s x r₀ q pool e) (desk : q.desk=h.front.desk)
    (legal : u.Legal) {c : Nat} (hc : PortCopyWalk.minimum B₀≤c) (deg : Nat)
    (site₀ : Linked B₀ ret front back reject resume
      (PortCopyWalk.after (make B₀) (boundary B₀.tab pre)) more)
    (pc : x.pc=addr pre)
    (free : Vacant (eval s) h.board.newGates) (perm : L.Perm (h.board.X++h.board.Y))
    (feed : Feed B₀.tab u h reg x L root) :
    ∃w y s₂ j pairs n,
      PortCopyWalk.EpochComplete B₀.tab u q₀ S v₀ s w (PortRoster.Picks.selected r₀ L) h reg.A reg.J s₂ j pairs resume y ∧
      PortGauge.Trim.Resident B₀.tab u h.board reg y ∧ Backup.Linked (physical u.n) reg y h.board ∧
      y.value=x.value ∧ Crossing B₀.tab u reg x y ∧
      Segment (PortController.step (PortDispatchLedger.body B₀ ret front back) sc u) x y n ∧
      n≤ceiling u.n+PortBill.cost (PortPrefix.diff
        (PortPrefix.spent u.n (finalBook u v₀ s s₂ h j pairs)) (PortPrefix.spent u.n v₀))
        (PortResidual.tariff B₀ c deg u.n) := by
  obtain ⟨w,z,p,a,val,d,bank⟩:=bankForPeel ok legal input desk perm feed
  obtain ⟨n₀,g,f⟩ := lead site₀ p pc
  have moved := d.relocate (addr (cutIn B₀.tab pre))
  have pin := a.pins
  have ord := a.place.order
  have sizes := a.place.lowerZone legal
  obtain ⟨y,s₂,j,pairs,n,out,⟨i,ar,at₀,still⟩,grow,go,pay⟩ :=
    PortCopyWalk.paidEpoch (pre:=cutIn B₀.tab pre) (A:=reg.A) (J:=reg.J)
      ok ap room prev moved.input desk legal hc deg site₀ rfl
      moved.form free moved.rows moved.cols moved.arrays
      (pin.move (fun _ l _=>moved.upper _ (by omega)))
  obtain ⟨m,k,e⟩:=PortGauge.Trim.port legal a moved.upper moved.val ar at₀ still
  unfold frontTime at f
  rw [Seed.walkLen ok perm] at f
  have cap := Seed.selectBound (Nat.lt_of_lt_of_le legal.1 legal.2.1) h.board.X.length
  unfold PortCopyWalk.slack at pay
  refine ⟨_,y,s₂,j,pairs,_,out,m,k,e.trans val,⟨Nat.le_trans (Nat.le_of_eq bank.alloc) grow,?_⟩,
    PortController.join g go,by omega⟩
  intro i low high b₁ b₂
  have base : archive B₀.tab u.n≤extent B₀.tab u := by unfold extent positions queueBase PortChart.flags;omega
  have smaller : positions B₀.tab u≤extent B₀.tab u := Nat.le_add_right _ _
  exact (still.keep _ low (by omega)).trans
    ((ar.preserve _ (by omega) (by omega) (by omega) b₁ (by omega)).trans (bank.keep i low high b₂))



#print axioms crossEpoch
end Masks
end PortTwin

