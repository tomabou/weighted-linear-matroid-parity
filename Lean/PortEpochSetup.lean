import PortEpochCompactSurvey
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Compaction and roster reconstruction are a single fixed physical startup.
The startup is charged to the fresh blank whose initial matrix is the compacted one. -/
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


open PortBufferStart (blank)
open PortChart.Exit.Compact
open PortSeat (Restocked)
variable {storage : Nat→Nat→List Nat} {p : PortGauge.Trim.Region}


open PortGauge.Trim (Logged)
open PortGauge.Trim.Yard (Fenced)
open PortDispatchSteps (total)
open PortTwin.Masks (Crossing)
open PortSeat (Hooks Locator)

def setup (t : Table) := PortGauge.Trim.Pack.cmd t ;;ₚ PortSeat.fileRun t
def setupFee (t : Table) (n : Nat) := PortGauge.Trim.Pack.fee t n+PortSeat.fileFee n

theorem setupPrice (hn : 0<n) (hc : threshold a extra≤fuel) (deg : Nat) :
    1+setupFee a.tab n≤cost (PortBufferStart.reserve n) (tariff a fuel deg n) := by
  have lim₀ : StencilPivotBuild.price a.tab+7000+extra≤fuel:=Nat.le_trans (Nat.le_max_right _ _) hc
  have lim : StencilPivotBuild.price a.tab+7907≤PortAdaptive.factor (total a fuel) deg n :=
    Nat.le_trans (show _≤total a fuel by unfold total;omega)
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))
  have z:0<physical n:=Nat.mul_pos (by decide) hn
  have q:0<mass n:=Nat.mul_pos z (Nat.mul_pos z (FiveBound.width_pos hn))
  have base : (physical n)^2*width n=mass n:=by rw [Nat.pow_two,Nat.mul_assoc];rfl
  have bound : PortSeat.fileFee n≤6800*mass n:=PortSeat.fileCost hn
  have e:=Nat.mul_le_mul_right (mass n) lim
  rw [Nat.add_mul] at e
  unfold tariff
  rw [PortFuel.scale]
  simp only [cost,Bill.price,PortBill.rent,PortBufferStart.reserve,Nat.zero_mul,Nat.add_zero,base]
  change 1+((StencilPivotBuild.price a.tab+1106)*mass n+PortSeat.fileFee n)≤_
  rw [Nat.add_mul]
  omega

structure Cargo (c : Archive t sc u x) : Prop where
  region : Fenced t u c.base c.event.board (allocate t u c.base c.event.board)
  arena : Arena t u c.base x
  pin : x.index (control t u.n+17)=(allocate t u c.base c.event.board).A
  log : Logged c.event (allocate t u c.base c.event.board).A x
  hooks : Hooks x u.n c.base c.event.ledger c.path
  locate : Locator x u.n c.base
  bound : ∀i∈c.event.front.desk.shelf.axes,i<physical u.n

theorem setupRun (c : Archive t sc u x) (live : Cargo c) (legal : u.Legal)
    (wide : 128≤header t) (newer : c.event.Renewal sc u c.path storage) :
    ∃y,Runs sc u (setup t) x y (setupFee t u.n) ∧
      Restocked sc t u c.bid c.base c.event (allocate t u c.base c.event.board) c.path storage x y := by
  have cross₀ : Crossing t u (allocate t u c.base c.event.board) x x:=
    ⟨Nat.le_refl _,fun _ _ _ _ _=>rfl⟩
  obtain ⟨z,r,no⟩:=PortGauge.Trim.Pack.dualRun legal c.restart c.physical live.region
  have f := PortGauge.Trim.Pack.done legal newer live.region live.arena live.pin cross₀ c.physical live.log no
  obtain ⟨y,b,m⟩:=PortSeat.restockRun c.restart legal live.region wide live.hooks live.locate live.bound f
  exact ⟨y,r.seq b,m⟩

#print axioms setupPrice
#print axioms setupRun
end PortEpoch

