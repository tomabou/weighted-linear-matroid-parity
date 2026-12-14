import PortEpochFirstDrive
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Eliminate circular absolute addresses by two length lemmas: the
first archive PC is independent of its jump literals, and the Census
landing PC is independent of its own predecessor's jump literal. -/
namespace PortEpoch.Physical.Fixed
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

open PortGauge.Trim.Yard (vault)
open PortChart.Exit (indexWords)
open PortChart.PriceBank (program)
open PortEpoch.Later (Policy)
variable {pre₀ full : Program} {no elapsed : Nat}


open PortStrips.Boot (allowance crossing)
open PortReplayAt (Installed invoke)
open PortEpoch.Physical.Reader (prepare)
variable {entry : Program}


section
variable (a : Recipe .rect (2*K) (4*K+1)) (price : Cmd) (reject ret : Nat)
  (right gap start : Program)

def anchor (cross : Nat) :=
  PortPeelSite.pre a ret (front a price reject (PortStrips.Boot.linked a price cross right)) gap start

theorem anchorSize (z : Nat) :
    addr (anchor a price reject ret right gap start z)=
      addr (anchor a price reject ret right gap start 0) := by
  simp only [addr,anchor,PortPeelSite.pre,commit,toExit,PortRelease.before,
    PortTracked.front,PortWeighted.front,PortWeighted.pre,PortPivotProducer.front,
    PortPivotGuard.extend,PortPivotGuard.test,PortStencilPortal.site,
    PortStrips.Boot.linked,PortStrips.Boot.prefixAt,PortStrips.Boot.entryBlock,
    PortEpochRoute.junction,PortEpochRoute.more,PortEpochRoute.firstCode,
    PortEpochRoute.secondCode,PortEpochRoute.thirdCode,PortNativePC.codeSite,
    PortSplitPC.chunk,PortScanBoot.middle,PortRosterBootPC.middle,
    PortLaunch.Tracking.middle,PortLaunch.Tracking.insert,PortLaunch.restOf,
    List.length_append,List.length_cons,List.length_nil,Cmd.length,StencilCode.length]

def landing := anchor a price reject ret right gap start
  (addr (anchor a price reject ret right gap start 0))

theorem landingEq :
    let e:=landing a price reject ret right gap start
    e=PortPeelSite.pre a ret (front a price reject (assembled a price e right)) gap start := by
  intro e
  change e=anchor a price reject ret right gap start (addr e)
  have eq : addr e=addr (anchor a price reject ret right gap start 0) :=
    anchorSize a price reject ret right gap start _
  rw [eq]
  rfl

end

open PortReplayAt (place)
variable {start : Program}

theorem destination (hit : Nat) :
    addr (Later.transaction a price reject ret middle gap (place (prepare a.tab) entry hit) no)=
    addr (Later.transaction a price reject ret middle gap (place (prepare a.tab) entry 0) no) := by
  simp only [Later.transaction,Later.beginAt,Census.gate,Census.branch,PortSplitPC.chunk,
    PortReplayAt.place,addr,List.length_append,List.length_cons,List.length_nil,Cmd.length]

#print axioms anchorSize
#print axioms landingEq
#print axioms destination
end PortEpoch.Physical.Fixed
