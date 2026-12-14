import PortEpochAperture
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Exact factor, graft and explicit-reset accounting for the two physical suffixes. -/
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
open FiveStoreBudget (forced)
open FiveBill (touches)
open PortPivotSeries (edits Legal)

theorem noGraftEpoch (a : Tags Nat) (m : Nat→Nat) (U : FiveStore.Mat F) (ps : List (Gate Nat)) :
    touches (ops a m U ps)=0 := by
  induction ps generalizing U with
  | nil => rfl
  | cons p ps ih =>
    change 0+(0+touches (ops a m (ParityInstall.write a m U p) ps))=0
    rw [ih]

theorem noForceEpoch (U : FiveStore.Mat F) (pairs : Pairs) :
    forced (edits U pairs)=0 := by
  induction pairs generalizing U with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨d,r⟩:=p
    change 0+forced (edits (FiveGraft.pivot U d r) ps)=0
    rw [ih]

theorem countsMore {extra : List (FiveStore.Op F)}
    (prior : PortTrace.Counts N v.log) (noGraft : touches extra=0)
    (noForce : forced extra=0) (space : adds v.log.edits+adds extra ≤4*N) :
    PortTrace.Counts N {v.log with edits:=v.log.edits++extra} := by
  refine ⟨prior.queries,?_,?_,?_,prior.scans,prior.outer,prior.inner⟩
  · change touches (v.log.edits++extra)≤_
    unfold touches at noGraft ⊢
    rw [List.map_append,List.sum_append_nat,noGraft,Nat.add_zero]
    exact prior.grafts
  · change adds (v.log.edits++extra)≤_
    unfold adds at space ⊢
    rw [List.map_append,List.sum_append_nat]
    exact space
  change forced (v.log.edits++extra)≤_
  unfold forced at noForce ⊢
  rw [List.map_append,List.sum_append_nat,noForce,Nat.add_zero]
  exact prior.forcedResets

theorem countsChronological (prior : PortTrace.Counts (physical u.n) v.log)
    (room : Headroom u v h) (old : held u.n (log v s h j) s₂)
    (good : Legal (physical u.n) (eval s₂) pairs)
    (len : pairs.length=(h.board.X++h.board.C).length) :
    Account u.n (log v s h j) ∧ Account u.n (finalBook u v s s₂ h j pairs) ∧
    adds (finalBook u v s s₂ h j pairs).log.edits=
      adds v.log.edits+(2*h.board.newGates.length+pairs.length) := by
  let ps:=h.board.newGates
  let a:=h.board.tags h.board.matching
  let m:=h.board.matching
  have facts:=PortTwin.lengths a m (eval s) ps
  have step:=PortPivotSeries.length (eval s₂) pairs
  have eq : adds (log v s h j).log.edits=adds v.log.edits+2*ps.length:=by
    change adds (v.log.edits++ops a m (eval s) ps)=_
    have e:=facts.2.1
    unfold adds at e ⊢
    rw [List.map_append,List.sum_append_nat,e]
  change adds v.log.edits+(2*ps.length+_)≤_ at room
  have first:Account u.n (log v s h j):=by
    refine ⟨countsMore prior (noGraftEpoch a m (eval s) ps) facts.2.2.1 ?_,_,old⟩
    rw [facts.2.1]
    omega
  refine ⟨first,⟨?_,_,PortPivotSeries.same old pairs⟩,?_⟩
  · unfold finalBook updated
    rw [PortPivotSeries.ledger u.n _ good]
    exact countsMore first.counts step.2.1 (noForceEpoch (eval s₂) pairs)
      (by rw [step.2.2];omega)
  unfold finalBook updated
  rw [PortPivotSeries.ledger u.n _ good]
  change adds ((log v s h j).log.edits++edits (eval s₂) pairs)=_
  have e:=step.2.2
  unfold adds at e eq ⊢
  rw [List.map_append,List.sum_append_nat,eq,e,Nat.add_assoc]

#print axioms countsChronological
end PortCopyWalk

