import PortCopyReserve
/-! A single prefix difference pays for the old matching, preparation,
two rank updates per new gate, full roster rewrite, second matching,
all real pivots, every reset, and positional replay. 427*(|X|+1)*N
of additional credit is earmarked for the first bitmap selection. -/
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


def slack (u : Input F P) (h : Harvest F P) := 427*((h.board.X.length+1)*physical u.n)
def seedFee (t : Table) (u : Input F P) (h : Harvest F P) :=
  PortTwin.Seed.fee t u.n h.board.X.length h.board.newGates.length

theorem fit (ok : h.Contact sc u)
    (sched : Schedule (lines u.m u.n) (physical u.n) v.log)
    (input : Prepared t u b S v s x r q xs sched.record) (desk : q.desk=h.front.desk)
    (none : sched.record.inside=[]) (empty : cuts sched.record.start=[]) (legal : u.Legal) :
    (h.board.X++h.board.Y).length+2*h.board.newGates.length≤physical u.n := by
  have work:=PortCopyLedger.workload ok input desk none empty
  obtain ⟨pos,bnd⟩:=PortBill.dimensions legal.1 legal.2.1
  have q:=(PortLedger.totals pos (PortCopyLedger.valid sched.valid h.board.newGates.length)).liveNames
  simp only [Proposal.C,Proposal.T,List.length_append,List.length_map] at work ⊢
  omega

theorem Complete.pay (B : Recipe .rect (2*l) (4*l+1)) (hn : 0<u.n)
    (hc : minimum B≤c) (deg : Nat)
    (old : Certified u.m u.n v)
    (small : (h.board.X++h.board.Y).length+2*h.board.newGates.length≤physical u.n)
    (q : Complete B.tab u b S v s x r h A J s₂ j pairs resume y) :
    slack u h + limit B (seedFee B.tab u h) (pivotPrice B.tab) deg u h v s s₂ j pairs ≤
      cost (diff (spent u.n (updated u (log v s h j) s₂ pairs)) (spent u.n v)) (tariff B c deg u.n) := by
  obtain ⟨_,_,_,_,_,p,_⟩:=q.core
  let mid:=log v s h j
  let last:=updated u mid s₂ pairs
  let debit := diff (spent u.n last) (spent u.n mid)
  have ext : Extends v mid :=
    (PortCopyLedger.changes v s (h.board.tags h.board.matching) h.board.matching h.board.newGates j).1
  have combine := PortCue.costCarry (spent u.n v) (spent u.n mid)
    (spent u.n last) (tariff B c deg u.n) (PortPrefix.progress hn old q.interim ext).1
    (PortPrefix.progress hn q.interim p.valid p.extension).1
  have paid := retain B hn hc deg (d:=h.board.newGates.length) (j:=j)
    (bs:=diff (spent u.n mid) (spent u.n v))
    (PortCopyLedger.invoice u.n v s (h.board.tags h.board.matching) h.board.matching h.board.newGates j)
  have room := covered B hc u.n deg debit
  have a : PortRankLedger.Billed u.n mid (PortPivotSeries.book u.n mid s₂ pairs) debit :=
    .inl rfl
  have enough := PortPeelSalary.amount (kernel B u.n) p.returned.legal a
    (.inl (List.length_pos_iff.mp q.active))
  rw [Nat.max_eq_right q.active] at enough
  have major:=Nat.mul_le_mul_left (spare B.tab) enough
  have seen:=p.returned.rows.length_eq
  rw [List.length_map,List.length_append] at seen
  have low : h.board.X.length≤physical u.n:=by rw [List.length_append] at small;omega
  have fixed:=chargeFixed B.tab hn q.active (by omega : h.board.X.length≤pairs.length) low small
  dsimp only [debit,last,mid] at major room combine paid
  unfold slack limit seedFee bill
  omega

#print axioms fit
#print axioms Complete.pay
end PortCopyWalk
