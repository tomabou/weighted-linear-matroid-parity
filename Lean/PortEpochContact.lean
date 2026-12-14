import PortEpochInk
import PortEpochCycles
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Genuine later-epoch terminal contact. The dispatch returns the normalized
physical dual and extends exactly the old book. No blank book or forced flush
is inserted before the exchange. -/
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



variable {t : Table} {e : PortLedger.Record}

structure ExitData (t : Table) (u : Input F P) (h : Harvest F P) (d : Bid) (v : Book F P)
    (s : Store F) (r : Roster) (q : Log F P) (pool : List Nat) (R : Nat) (copy : Bool)
    (onset : Program) (x : Ctrl F P) (e : PortLedger.Record) : Prop where
  input : Prepared t u d (initialLabels u h.board.B) v s x r q pool e
  desk : q.desk=h.front.desk
  pos : x.pc=addr onset
  free : PortTwin.Vacant (eval s) h.board.newGates
  arena : Arena t u R x
  floor : control t u.n+17≤R
  selected : ∃ xs, List.Perm xs h.walk ∧ Dossier copy t u h R x xs
  columns : Shadow x (allocate t u R h.board) h


structure PaidSpace (u : Input F P) (v : Book F P) (h : Harvest F P) : Prop where
  aperture : PortCopyWalk.Aperture u h
  room : PortCopyWalk.Headroom u v h

theorem PaidSpace.measured (legal : u.Legal) (ok : h.Contact sc u)
    (charged : adds v.log.edits≤111*lines u.m u.n+4)
    (fewKeys : h.ledger.cs.length+1≤4*lines u.m u.n) : PaidSpace u v h := by
  have bound := PortCopyWalk.measuredAperture legal ok fewKeys
  exact ⟨bound,bound.headroom legal charged⟩

theorem PaidSpace.flexible (legal : u.Legal) (ok : h.Contact sc u)
    (sched : BoardCalendar.Flexible (lines u.m u.n) (physical u.n) v.log)
    {label : Nat→Nat} (p : PortChart.Exit.Chronicle.Placement u h.ledger sched.record.last label) :
    PaidSpace u v h := by
  have bound := PortCopyWalk.aperture legal ok (p.bound sched.valid.final ok.phase.base.escrow.unique)
  exact ⟨bound,bound.flexible legal sched⟩

theorem supply (a : Recipe .rect (2*K) (4*K+1)) (hn : 0<n) (credit : 0<extra) :
    PortGauge.Trim.Yard.Ink.supplement a n fuel deg≤reserve a n fuel deg extra := by
  have z : 0<physical n:=Nat.mul_pos (by decide) hn
  have h : 0<mass n := Nat.mul_pos z (Nat.mul_pos z (FiveBound.width_pos hn))
  have w:=Nat.mul_pos credit h
  change preFee n+1+dualSupplement a n fuel deg≤preFee n+dualSupplement a n fuel deg+extra*mass n
  omega

theorem finishMeasured (legal : u.Legal) (hc : threshold a extra≤fuel)
    (deg : Nat) (plan : Layout a price reject ret middle gap tail copy resume onset more)
    (pr : h.Restart sc u routes) (budget : Account u.n v) (space : PaidSpace u v h)
    (tags : ExitData a.tab u h d v s r q pool R copy onset x e) :
    ∃ w z j, Account u.n w ∧ Extends v w ∧ size v<size w ∧
      Segment (step (body a price reject ret middle gap tail) sc u) x z j ∧
      j ≤ PortGauge.Trim.Yard.Ink.supplement a u.n fuel deg +
        cost (diff (spent u.n w) (spent u.n v)) (tariff a fuel deg u.n) ∧
      Returned a.tab sc u h d routes R resume z := by
  have cap : PortGauge.Trim.minimum a≤fuel :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_left _ _) hc)
  obtain ⟨xs,order,rec₀⟩ := tags.selected
  have perm := order.trans pr.contact.exact.2.2.1
  obtain ⟨w,y,s₂,j,pairs,z,s₃,n,out,post,pc,seg,pay⟩ :=
    PortGauge.Trim.Yard.Ink.executeEpoch pr.contact pr.busy routes space.aperture space.room budget tags.input tags.desk
      legal cap deg plan.site tags.pos tags.free perm tags.arena tags.floor rec₀ tags.columns
  obtain ⟨strict,valid,grows⟩ := out.progress
  exact ⟨_,z,n,valid,grows,strict,seg,pay,pr,⟨s₃,post⟩,pc⟩



#print axioms PaidSpace.measured
#print axioms PaidSpace.flexible
#print axioms finishMeasured
end PortEpoch

