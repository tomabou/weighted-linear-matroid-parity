import PortEpochTarget
import PortChartGaugeYardExecute
import PortChartContactRestart

/-! A genuine physical exchange at the end of an epoch. The control
layout, historical identities, and current data are inputs, not a
presupposed bound on the rest of the computation. -/
namespace PortEpoch
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical Word
open PortBill (physical cost ceiling resetLimit)
open PortPrefix (Certified Extends Book spent diff size tab)

open PortTracked (body front back)
open PortController (step join)
open PortResidual (period tariff monotone)
open PortDispatchLedger (kernel)

open RollKernel (Recipe)
open TensorBlocks (Table)
open FiveBound (width)
open StencilPort (header)
open PortGauge.Trim (dualSupplement squareFee passFee)

set_option maxHeartbeats 2800000
set_option maxRecDepth 7500
set_option linter.unusedSectionVars false
variable {K fuel deg n extra reject ret : Nat} {a : Recipe .rect (2*K) (4*K+1)}

open PhaseMachine (Bill)
open PortBill (invoice visits)
open PortPrefix (sum_more resets_more)
open FiveStoreBudget (adds)
open FiveScanCost (total)
open FiveIndexCost (paths)
open ParityPrice (Lex)
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {v w : Book F P} {m : Nat}
  {D : Job F P} {x y z : Ctrl F P} {price : Cmd} {middle right gap tail : Program}
  {cross C : Nat}

open PortGauge.Trim (Shadow)
open PortGauge.Trim.Yard (allocate)
open PortGauge.Trim.Yard.Ink (Site Dossier)
open PortGauge.Reroll (control)
open PortChart.Exit (Harvest)
open PortBill (lines)
open PortScanArena (Arena)
open PortWalkPath (Prepared)
open PortCopyWalk (finalBook)
open PortTrace (Schedule)
open FiveStore (Store eval)
open PortPivot (Bid)
open PortRoster (Roster)
open PortStrips (linked Found)
open PortAtlas (Cycle)
open BoardCalendar (Log)
open ParityDefect (defect)
variable {h : Harvest F P} {d : Bid} {s : Store F} {r : Roster}
  {q : Log F P} {pool xs : List Nat} {R resume i j : Nat} {copy : Bool} {onset more : Program}
  {routes : Nat→List Nat} {b : Cycle F P}


structure Layout (a : Recipe .rect (2*K) (4*K+1)) (price : Cmd)
    (reject ret : Nat) (middle gap tail : Program)
    (copy : Bool) (resume : Nat) (onset more : Program) : Prop where
  site : Site a copy ret (front a price reject middle)
    (back a price reject ret middle gap tail) reject resume onset more

structure Unused (t : Table) (u : Input F P) (h : Harvest F P) (d : Bid) (v : Book F P)
    (s : Store F) (r : Roster) (q : Log F P) (pool : List Nat) (x : Ctrl F P) : Prop where
  desk : q.desk=h.front.desk
  tickets : ∃ p : Schedule (lines u.m u.n) (physical u.n) v.log,
    Prepared t u d (initialLabels u h.board.B) v s x r q pool p.record ∧
      p.record.inside=[] ∧ PortLedger.cuts p.record.start=[] ∧ p.exchange.rows.length=0

structure Ready (t : Table) (u : Input F P) (h : Harvest F P) (d : Bid) (v : Book F P)
    (s : Store F) (r : Roster) (q : Log F P) (pool : List Nat) (R : Nat) (copy : Bool)
    (onset : Program) (x : Ctrl F P) : Prop extends Unused t u h d v s r q pool x where
  pos : x.pc=addr onset
  free : PortTwin.Vacant (eval s) h.board.newGates
  arena : Arena t u R x
  floor : control t u.n+17≤R
  selected : ∃ xs, List.Perm xs h.walk ∧ Dossier copy t u h R x xs
  columns : Shadow x (allocate t u R h.board) h

structure Returned (t : Table) (sc : Scalars P) (u : Input F P) (h : Harvest F P)
    (d : Bid) (routes : Nat→List Nat) (R resume : Nat) (z : Ctrl F P) : Prop where
  restart : h.Restart sc u routes
  physical : ∃ store, PortShadow.Dual t u d h (allocate t u R h.board) routes z store
  pc : z.pc=resume

theorem execute (legal : u.Legal) (hc : threshold a extra≤fuel)
    (deg : Nat) (plan : Layout a price reject ret middle gap tail copy resume onset more)
    (pr : h.Restart sc u routes) (tags : Ready a.tab u h d v s r q pool R copy onset x) :
    ∃ w z j, Account u.n w ∧ Extends v w ∧ size v<size w ∧
      Segment (step (body a price reject ret middle gap tail) sc u) x z j ∧
      j ≤ PortGauge.Trim.Yard.Ink.supplement a u.n fuel deg +
        cost (diff (spent u.n w) (spent u.n v)) (tariff a fuel deg u.n) ∧
      Returned a.tab sc u h d routes R resume z := by
  have cap : PortGauge.Trim.minimum a≤fuel :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_left _ _) hc)
  obtain ⟨p,tagsOK,n,e,r⟩ := tags.tickets
  obtain ⟨xs,order,rec₀⟩ := tags.selected
  have perm := order.trans pr.contact.exact.2.2.1
  obtain ⟨w,y,s₂,j,pairs,z,s₃,n,out,post,pc,seg,pay⟩ :=
    PortGauge.Trim.Yard.Ink.execute pr.contact pr.busy routes p tagsOK tags.desk n e r
      legal cap deg plan.site tags.pos tags.free perm tags.arena tags.floor rec₀ tags.columns
  obtain ⟨strict,valid,grows⟩ := out.progress
  exact ⟨_,z,n,Account.ofCertified legal.1 legal.2.1 valid,grows,strict,seg,pay,pr,⟨s₃,post⟩,pc⟩

#print axioms execute
end PortEpoch
