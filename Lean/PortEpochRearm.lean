import PortEpochLaneClaim
import PortArchiveSupport
import PortChartGaugeFileRoutes
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Ready the signed-cap registers *before* harvesting the walk so that
the subsequent reader leaves both the selected list and its exact length
live. No post-hoc slot, price, or mask assignments are assumed. -/
namespace PortEpoch.Physical.Reader
open Lean.Grind ParityCode ParityPrice ParityMachine
open PortChart hiding physical
open PortBill (physical)
open PeelArray (Block)
open PortChart.Exit (Harvest)
open ParityBud (ends)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P}
  {i j k r N n A B T R g q p : Nat} {L M : List Nat}

open PortChart.Replay (hop)
open PortController (grand)
open ForestLine.Executable (Desk)
open PortEpoch.Physical.Sparse
open PortArm (slot owner pointer Directory)
variable {a : Desk F P}

open PortChart.Exit (Books)
variable {w : Books P} {S U V J : Nat} {lst ks : List Nat}

open PortGauge.Trim.Yard.Files (Home rootCell links)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortScanArena (Arena mark)
open PortRefresh (Plan)
open PortScrub (atStep atRun Step)
open StencilPort (header)
open PortFreshBank (Space)
open PortChart.Replay (Untouched)
open PortRoster (Roster)
open ParityPriceDigits (count)
variable {h : Harvest F P} {t : TensorBlocks.Table} {rr : Roster}
  {f past : Nat→Nat} {s : FiveStore.Store F} {routes : Nat→List Nat} {storage : Nat→Nat→List Nat}

open PortChart.Exit (Library signedNotes indexWords)
open PortGauge.Reroll (control)

open PortSeat (Locked handle depot)
open PortShadow (Signed)
open PortStrips (Board)
open PortGauge.Reroll (controlEq)
open PortChart.Exit.Reopen (bud)


open PortGauge.Trim.Yard.Files (Stage zeroCell)
open PortGauge.Trim.Yard (vault roof)
open PortGauge.Trim.Yard.Files.Repair (Preserved)
open PortSeat (Hooks Locator)
open PortChart.Exit.Chronicle (carried)

theorem Made.staged (p : Made t u R x y h s rr routes f past) (wide : 128≤header t)
    (d : Stage x u.n R (vault u.n R) h.ledger h.front.desk h.front.mark f past) :
    Stage y u.n R (vault u.n R) h.ledger h.front.desk h.front.mark f past := by
  have upper := d.space.upper
  have lo := d.space.nonzero
  have bounded := PortRoster.bounds t u
  have hi : 128≤control t u.n := by rw [controlEq];omega
  have low (i) (l : 83≤i) (e : i≤90) : y.index i=x.index i :=
    p.frame.same _ (by omega) (by omega) (by omega) (by omega)
  have high (i) (l : vault u.n R≤i) : y.index i=x.index i :=
    p.band wide _ (by unfold PortStrips.base;omega)
  refine ⟨p.ready.bank.toHome,d.space,p.ready.plan.words,p.ready.plan.bound,?_,?_⟩
  · have b:=d.control
    exact ⟨(low _ (by decide) (by decide)).trans b.dst,(low _ (by decide) (by decide)).trans b.last,
      (low _ (by decide) (by decide)).trans b.null,(low _ (by decide) (by decide)).trans b.read,
      (low _ (by decide) (by decide)).trans b.write,(low _ (by decide) (by decide)).trans b.stop,
      (low _ (by decide) (by decide)).trans b.rst,(low _ (by decide) (by decide)).trans b.endAt,
      (p.band wide _ (by unfold PortStrips.base zeroCell;omega)).trans b.clear⟩
  constructor
  · intro i e
    rw [high _ (by unfold links;omega)]
    exact d.pointer.low i e
  intro i e
  rw [high (_+1) (by unfold links;omega),high _ (d.pointer.low i e)]
  exact d.pointer.flagged i e

#print axioms Made.staged
end PortEpoch.Physical.Reader

