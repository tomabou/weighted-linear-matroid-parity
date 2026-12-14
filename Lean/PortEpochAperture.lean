import PortPackSite
import BoardChronicle
import PortEpochAccount
import PortEpochRaw
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Chronological factor reserve: ordinary contacts need not have started on an empty forest.
One existing live key contributes at most two copy edits. The measured walk length supplies
the pivot count; no historical query, event, reset, or edit is erased. -/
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

structure Aperture (u : Input F P) (h : Harvest F P) : Prop where
  old : 5*h.board.X.length+1≤2*physical u.n
  main : 5*(h.board.X++h.board.C).length+1≤2*physical u.n
  fit : (h.board.X++h.board.Y).length+2*h.board.newGates.length≤physical u.n
  slots : 2*h.board.newGates.length+(h.board.X++h.board.C).length≤17*lines u.m u.n-4

theorem measuredAperture (legal : u.Legal) (ok : h.Contact sc u)
    (fewKeys : h.ledger.cs.length+1≤4*lines u.m u.n) : Aperture u h := by
  have len:=ok.annotation.all.length_eq
  rw [List.length_append] at len
  change _=h.ledger.cs.length at len
  have unique : (h.board.X++h.board.Y).Nodup := ok.exact.2.2.2.1
  have walk : h.walk.Perm (h.board.X++h.board.Y) := ok.exact.2.2.1
  have cut := ok.phase.base.escrow.transaction ok.phase.base.armed.ready.live ok.cards.openEdges
    ok.cards.ports ok.collision ok.distinct
  have sub : h.walk⊆h.front.desk.shelf.axes := by
    intro i m
    rcases List.mem_append.mp (cut.listed.subset m) with l|r
    · exact List.mem_append_left _ (h.front.desk.shelf.rowSub h.walk l)
    exact List.mem_append_right _ (h.front.desk.shelf.colSub h.walk r)
  have few := PortLedger.placed (xs:=h.board.X++h.board.Y) (ys:=h.front.desk.shelf.axes)
    ⟨unique,walk.symm.subset.trans sub⟩

  rw [PortCopyLedger.axes ok] at few
  obtain ⟨pos,room⟩:=PortBill.dimensions legal.1 legal.2.1
  have cap : PortController.span u ≤ 2*lines u.m u.n+1 := by
    unfold PortController.span lines
    omega
  have eq := PortTwin.Seed.walkLen ok (List.Perm.refl (h.board.X++h.board.Y))
  simp only [List.length_append] at few eq
  constructor <;> try simp only [Proposal.C,Proposal.newGates,ParityConnect.reserved,List.length_append,
    List.length_map]
  all_goals omega

theorem aperture (legal : u.Legal) (ok : h.Contact sc u)
    (fewKeys : h.ledger.cs.length≤2*lines u.m u.n) : Aperture u h := by
  obtain ⟨pos,_⟩:=PortBill.dimensions legal.1 legal.2.1
  exact measuredAperture legal ok (by omega)

def Headroom (u : Input F P) (v : Book F P) (h : Harvest F P) :=
  adds v.log.edits + (2*h.board.newGates.length+(h.board.X++h.board.C).length) ≤4*physical u.n

theorem Aperture.headroom (p : Aperture u h) (legal : u.Legal) 
    (charged : adds v.log.edits≤111*lines u.m u.n+4) : Headroom u v h := by
  obtain ⟨pos,room⟩:=PortBill.dimensions legal.1 legal.2.1
  have := p.slots
  unfold Headroom
  omega

theorem Aperture.available (p : Aperture u h) (legal : u.Legal)
    (sched : Schedule (lines u.m u.n) (physical u.n) v.log) : Headroom u v h := by
  apply p.headroom legal
  obtain ⟨pos,_⟩:=PortBill.dimensions legal.1 legal.2.1
  have e:=(PortTrace.edits sched.tickets).1
  rw [←sched.editEq] at e
  exact Nat.le_trans e (PortTrace.reserve_count (PortLedger.totals pos sched.valid) sched.exchangeOK)

#print axioms measuredAperture
#print axioms aperture
#print axioms Aperture.available
end PortCopyWalk

