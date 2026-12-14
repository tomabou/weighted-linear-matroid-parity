import PortEpochFirstLen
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
open PortReplayAt (invoke)
open PortEpoch.Physical.Reader (prepare)
variable {entry : Program}


open PortReplayAt (place)
variable {start : Program}

private theorem layoutPre {main : Program} {cmd : Cmd} {z : Nat}
    (eq : entry=PortPeelSite.pre a ret main gap start) :
    PortPeelSite.pre a ret main gap (start++(cmd.emit (addr entry)++[Inst.jump z]))=
      place cmd entry z := by
  subst entry
  simp only [PortPeelSite.pre,commit,place,List.append_assoc]

private theorem layoutPrefix {cmd nxt : Cmd} {z q : Nat}
    (s : PortReplayAt.Installed full nxt (place cmd entry z) q) : PortReplayAt.Installed full cmd entry z := by
  obtain ⟨rest,rfl⟩:=s
  unfold PortReplayAt.Installed
  simp only [place,List.append_assoc]
  exact ⟨_,rfl⟩

theorem layoutPut
    (eq : entry=PortPeelSite.pre a ret (front a price reject middle) gap start)
    (more : Program) (no : Nat) :
    ∃ tail pre₀, Census.Together a price reject ret middle gap tail false pre₀ more no ∧
      PortReplayAt.Installed (body a price reject ret middle gap tail) (prepare a.tab) entry
        (addr (Later.transaction a price reject ret middle gap pre₀ no)) := by
  let dest:=addr (Later.transaction a price reject ret middle gap (place (prepare a.tab) entry 0) no)
  let suffix:=(prepare a.tab).emit (addr entry)++[Inst.jump dest]
  obtain ⟨tail,site⟩:=Census.joint a price reject ret middle gap (start++suffix) false more no
  have step : PortPeelSite.pre a ret (front a price reject middle) gap (start++suffix) =
      place (prepare a.tab) entry dest :=layoutPre eq
  rw [step] at site
  refine ⟨tail,place (prepare a.tab) entry dest,site,?_⟩
  rw [destination dest]
  exact layoutPrefix site.ready

theorem lay (a : Recipe .rect (2*K) (4*K+1)) (price : Cmd) (reject ret : Nat)
    (right gap start more : Program) (no : Nat) :
    let e:=landing a price reject ret right gap start
    let m:=assembled a price e right
    ∃tail pre₀, Census.Together a price reject ret m gap tail false pre₀ more no ∧
      Wired a price reject ret e right gap tail pre₀ no := by
  exact layoutPut (landingEq a price reject ret right gap start) more no

#print axioms lay
end PortEpoch.Physical.Fixed
