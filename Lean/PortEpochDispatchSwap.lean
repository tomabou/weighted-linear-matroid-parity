import PortEpochContact
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! End-of-scan terminal branch of Later.Policy.react. The proof does not leave an
existential path cost, post-chart choice, or collapse of the historical ledger to the caller. -/
namespace PortEpoch.Later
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

open PortChart.Exit (graph Roots SignedDiary)
open PortChart.Exit.Reopen.Gauge.Mixed (Folios)
open PortPivot (phase2)
variable {t : Table} {orig : Ctrl F P} {prior : PortRosterBootPC.Ready t price D orig}
   {notes : Nat→List Nat}



variable {events : PortLedger.Record}

theorem reachedSwap (c : Survey a.tab sc u v x)
    (hit : c.line.desk.meet=some (i,j))
    (different : c.line.desk.ancestorAt i≠c.line.desk.ancestorAt j)
    (pages : Pages c) (legal : u.Legal) (hc : threshold a extra≤fuel) (credit : 0<extra)
    (deg : Nat) (plan : Layout a price reject ret middle gap tail copy resume onset more)
    (gate : c.deficit=2 → resume=endPC a price reject ret middle gap)
    (budget : Account u.n v) (space : PaidSpace u v (c.tag i j))
    (tags : ExitData a.tab u (c.tag i j) c.bid v c.store r q pool R copy onset x events) :
    ∃ w y n, Account u.n w ∧ Extends v w ∧
      Segment (step (body a price reject ret middle gap tail) sc u) x y n ∧
      n≤cost (diff (spent u.n w) (spent u.n v)) (tariff a fuel deg u.n) +
        reserve a u.n fuel deg extra ∧
      Swap (fun {_x} z=>Loaded z) (endPC a price reject ret middle gap) c y := by
  have pr:=c.diary.restart c.present c.roots c.folios hit different
  obtain ⟨w,z,n,paid,extends₁,_,r,cap,ret⟩:=finishMeasured legal hc deg plan pr budget space tags
  obtain ⟨s,dual⟩:=ret.physical
  have lim := supply (fuel:=fuel) (deg:=deg) a (Nat.lt_of_lt_of_le legal.1 legal.2.1) credit
  exact ⟨w,z,n,paid,extends₁,r,by omega,i,j,R,s,hit,different,dual,pages.swap hit different dual,
    fun h=>ret.pc.trans (gate h)⟩

theorem swapMeasured (c : Survey a.tab sc u v x)
    (hit : c.line.desk.meet=some (i,j))
    (different : c.line.desk.ancestorAt i≠c.line.desk.ancestorAt j)
    (pages : Pages c) (legal : u.Legal) (hc : threshold a extra≤fuel) (credit : 0<extra)
    (deg : Nat) (plan : Layout a price reject ret middle gap tail copy resume onset more)
    (gate : c.deficit=2 → resume=endPC a price reject ret middle gap)
    (budget : Account u.n v) (charged : adds v.log.edits≤111*lines u.m u.n+4)
    (fewKeys : c.purse.cs.length+1≤4*lines u.m u.n)
    (tags : ExitData a.tab u (c.tag i j) c.bid v c.store r q pool R copy onset x events) :
    ∃ w y n, Account u.n w ∧ Extends v w ∧
      Segment (step (body a price reject ret middle gap tail) sc u) x y n ∧
      n≤cost (diff (spent u.n w) (spent u.n v)) (tariff a fuel deg u.n) +
        reserve a u.n fuel deg extra ∧
      Swap (fun {_x} z=>Loaded z) (endPC a price reject ret middle gap) c y := by
  have pr:=c.diary.restart c.present c.roots c.folios hit different
  exact reachedSwap c hit different pages legal hc credit deg plan gate budget
    (PaidSpace.measured legal pr.contact charged fewKeys) tags

theorem swapFlexible (c : Survey a.tab sc u v x)
    (hit : c.line.desk.meet=some (i,j))
    (different : c.line.desk.ancestorAt i≠c.line.desk.ancestorAt j)
    (pages : Pages c) (legal : u.Legal) (hc : threshold a extra≤fuel) (credit : 0<extra)
    (deg : Nat) (plan : Layout a price reject ret middle gap tail copy resume onset more)
    (gate : c.deficit=2 → resume=endPC a price reject ret middle gap)
    (sched : BoardCalendar.Flexible (lines u.m u.n) (physical u.n) v.log)
    {label : Nat→Nat} (p : PortChart.Exit.Chronicle.Placement u c.purse sched.record.last label)
    (tags : ExitData a.tab u (c.tag i j) c.bid v c.store r q pool R copy onset x sched.record) :
    ∃ w y n, Account u.n w ∧ Extends v w ∧
      Segment (step (body a price reject ret middle gap tail) sc u) x y n ∧
      n≤cost (diff (spent u.n w) (spent u.n v)) (tariff a fuel deg u.n) +
        reserve a u.n fuel deg extra ∧
      Swap (fun {_x} z=>Loaded z) (endPC a price reject ret middle gap) c y := by
  have pr:=c.diary.restart c.present c.roots c.folios hit different
  obtain ⟨g,room⟩:=PortBill.dimensions legal.1 legal.2.1
  have budget : Account u.n v:=⟨sched.counts g room,c.store,c.history⟩
  exact reachedSwap c hit different pages legal hc credit deg plan gate budget
    (PaidSpace.flexible legal pr.contact sched p) tags

#print axioms reachedSwap
#print axioms swapMeasured
#print axioms swapFlexible
end PortEpoch.Later

