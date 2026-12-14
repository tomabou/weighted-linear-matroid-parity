import PortChartSignedDate
import BoardChronicleMirrorEvent
import PortEpochLocal
import PortOwnerAwake
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Common resident representation for a signed, noninitial epoch. The logical
state and physical owner view need not have the same block numbering.
No input-specific survey, active matrix, or recomputed root is presumed. -/
namespace PortEpoch.Later
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical Word
open PortChart.Exit
open PortBill (physical)
open ForestLine.Executable (Desk)
open TensorBlocks (Table)
open PortRoster (Roster)
open PortPivot (Bid)
open PortPrefix (Book)
open FiveStore (Store)
open PortChart.Exit.RoundState.Rotor (Sheet Ready)
open PortChart.Exit.SignedSweep (populateVia populatedVia Flags)
open PortChart.Exit.Sweeper (Realized)
open PortOwnerView (AwakeView)
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {V : Book F P} {t : Table} {x : Ctrl F P}

structure Awake (t : Table) (sc : Scalars P) (u : Input F P) (V : Book F P) (x : Ctrl F P) where
  R : Nat
  s : Store F
  r : Roster
  bid : Bid
  X : Sheet F P
  d : Desk F P
  ds : Nat→Option Nat
  num : Nat→Nat
  past : Nat→Nat
  ready : PortChart.Exit.RoundState.Rotor.Ready sc u X
  view : AwakeView X.line.desk d X.line.mark ds
  file : PortGauge.Trim.Yard.Files.Repair.Ready t u R x s r X.book d ds num past
  signed : PortShadow.Signed u.n R x d X.book
  loc : PortSeat.Locator x u.n R
  locked : PortSeat.Locked x u.n R X.book X.routes
  strips : PortStrips.Board t u R d x
  flags : Flags t u bid X.line x
  old : Realized X.line s
  prior : PortPivotBook.held u.n V s
  mirror : PortChart.Exit.Mirror X.line X.book X.routes

def Awake.current (g : Awake t sc u V x) : Survey t sc u V x where
  line := g.X.line
  purse := g.X.book
  notes := g.X.words
  routes := g.X.routes
  bid := g.bid
  store := g.s
  present := g.ready.state.present
  diary := g.ready.state.diary
  roots := g.ready.state.roots
  folios := g.ready.state.folios
  aliases := ⟨id,by rw [←g.view.shelf];exact g.file.plan.bound,
    by rw [List.map_id,←g.view.shelf];exact g.file.plan.clear⟩
  buffer := g.file.live
  table := fun i m j n=>(g.old.1 i m j n).symm
  history := g.prior
  flags := g.flags

theorem Awake.pages (g : Awake t sc u V x) : Pages g.current :=
  ⟨g.ready.state.both,⟨g.X.pages,g.ready.state.prior⟩,g.ready.state.escorts⟩

theorem Awake.axes (g : Awake t sc u V x) {i : Nat} (m : i∈g.X.line.desk.shelf.axes) :
    i<physical u.n := by
  rw [←g.view.shelf] at m
  exact g.file.plan.bound i m

#print axioms Awake.pages
#print axioms Awake.axes
end PortEpoch.Later
