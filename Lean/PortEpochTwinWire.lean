import PortEpochFirstTarget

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
open PortReplayAt (invoke)
open PortEpoch.Physical.Reader (prepare)
variable {entry : Program}


open PortReplayAt (place)
variable {start : Program}


private theorem installed_append {one two extra₀ : Program} {op : Cmd} {address : Nat}
    (h : PortReplayAt.Installed one op entry address) (e : two=one++extra₀) :
    PortReplayAt.Installed two op entry address := by
  obtain ⟨rest,z⟩:=h
  exact ⟨rest++extra₀,by rw [e,z,List.append_assoc]⟩

private theorem pairSites {next suffix : Program}
    (e : body a price reject ret middle gap next=body a price reject ret middle gap tail++suffix)
    (first : Census.Together a price reject ret middle gap tail false pre₀ more no) :
    Census.Together a price reject ret middle gap next false pre₀ (more++suffix) no := by
  have l := first.site.site.bitmap
  refine ⟨⟨⟨⟨?_,installed_append l.replay e⟩,installed_append first.site.site.installed e⟩⟩⟩
  have m:=l.solver
  unfold PortPeelRoute.Site at m ⊢
  rw [show PortDispatchLedger.body a ret (front a price reject middle)
    (back a price reject ret middle gap next)=_ from e,body,m]
  simp only [PortPivotLoop.body,PortPivotProducer.body,PortDispatchLedger.body,
    PortStencilPortal.wrap,List.append_assoc]

theorem twins (a : Recipe .rect (2*K) (4*K+1)) (price : Cmd) (reject ret : Nat)
    (right gap start more₀ more₁ : Program) (no : Nat) :
    let e:=landing a price reject ret right gap start
    let m:=assembled a price e right
    ∃tail first second suffix, Census.Together a price reject ret m gap tail false first
      (more₀++suffix) no ∧ Census.Together a price reject ret m gap tail true second more₁ no ∧
      Wired a price reject ret e right gap tail first no := by
  intro e m
  obtain ⟨l,p,f,w⟩:=lay a price reject ret right gap start more₀ no
  let r:=PortPeelSite.pre a ret (front a price reject m) gap l
  obtain ⟨tail,site⟩:=Census.joint a price reject ret m gap l true more₁ no
  have base : r=body a price reject ret m gap l:=(PortRelease.installed a ret (front a price reject m) gap l).symm
  obtain ⟨rest,z⟩:=site.ready
  let s := ((setup a.tab).emit (addr r)++[Inst.jump no])++rest
  have h : body a price reject ret m gap tail=body a price reject ret m gap l++s := by
    rw [←base,z]
    simp only [place,s,r,List.append_assoc]
  exact ⟨tail,p,r,s,pairSites h f,site,installed_append w h⟩

#print axioms twins
end PortEpoch.Physical.Fixed

