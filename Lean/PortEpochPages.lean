import PortEpochArchive
import PortChartBoundaryIgnition
import BoardEpochCharts

/-! The signed *logical* reload is already exact. Physical archives
retain a second, independent account of where the matrix and prices are.
This file derives the former from the old BR4 pages at a genuine hit.
-/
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

open PortChart.Exit (graph Roots SignedDiary)
open PortChart.Exit.Reopen.Gauge.Mixed (Folios)
open PortPivot (phase2)
variable {t : Table} {orig : Ctrl F P} {prior : PortRosterBootPC.Ready t price D orig}
   {notes : Nat→List Nat}

open PortController (span)
open PortChart.Exit (indexWords Double Escorts)
variable {storage : Nat→Nat→List Nat}

structure Pages (c : Survey t sc u v x) : Prop where
  both : Double c.line.desk.shelf c.purse
  old : ∃ q, PortChart.Exit.Archive u c.line c.purse c.routes q
  escort : Escorts c.purse c.routes

abbrev Loaded (c : Archive t sc u x) :=
  ∃ storage, c.event.Renewal sc u c.path storage

theorem Pages.swap {c : Survey t sc u v x} (m : Pages c)
    (hit : c.line.desk.meet=some (i,j))
    (different : c.line.desk.ancestorAt i≠c.line.desk.ancestorAt j)
    (dual : PortShadow.Dual t u c.bid (c.tag i j)
      (allocate t u R (c.tag i j).board) c.routes y s) :
    Loaded (c.finish hit different dual) := by
  obtain ⟨store,old⟩:=m.old
  exact ⟨store,c.diary.renewal c.present c.roots c.folios m.both old m.escort hit different⟩

theorem Loaded.compressed {c : Archive t sc u x} (h : Loaded c) :
    ∃ storage, PortChart.Exit.Compact.Renewed sc u c.event c.path storage := by
  obtain ⟨storage,r⟩:=h
  exact ⟨storage,r.compact⟩

/-- Installation must use the actual normalized chart; no post-epoch
identity renaming or shared raw-label assumption is made. -/
structure Installed (c : Archive t sc u x) (s : Survey t sc u w y) : Prop where
  line : s.line = PortChart.Exit.Compact.next u c.event c.path
  purse : s.purse = PortChart.Exit.Compact.accounts (span u) (PortChart.Exit.reserve c.event.board)
  routes : s.routes = PortChart.Exit.Compact.routed (span u) c.event c.path
  bid : s.bid = c.bid

theorem Installed.rank {c : Archive t sc u x} {z : Survey t sc u w y}
    (m : Installed c z) (h : Loaded c) : z.deficit=c.deficit := by
  obtain ⟨_,g⟩ := h.compressed
  rw [Survey.deficit,m.line,g.exactB,←c.restart.exactB]
  rfl

theorem Installed.pages {c : Archive t sc u x} {z : Survey t sc u w y}
    (m : Installed c z) (h : Loaded c) : Pages z := by
  obtain ⟨_,g⟩ := h.compressed
  refine ⟨?_,?_,?_⟩
  · rw [m.line,m.purse]
    exact g.ready.both
  · rw [m.line,m.purse,m.routes]
    exact ⟨_,g.archived⟩
  · rw [m.purse,m.routes]
    exact g.escorts

theorem Charts.loaded (hit : Found prior b s x r i j cross)
    (charts : Charts D b.line b.purse routes storage) :
    (contact b (indexWords b.line b.purse storage) i j).Renewal D.sc D.u routes storage := by
  have phase := hit.ready.state.circuit.phase
  exact (charts.diary phase.base).renewal ⟨phase.base,phase.free,phase.even⟩
    charts.roots charts.folios charts.both charts.prior charts.escorts hit.hit hit.separate

#print axioms Pages.swap
#print axioms Loaded.compressed
#print axioms Installed.rank
#print axioms Installed.pages
#print axioms Charts.loaded
end PortEpoch
