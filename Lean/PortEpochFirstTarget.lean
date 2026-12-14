import PortEpochFirstWire
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! After linking both back edges, the remaining obligation concerns
only the post-augmentation loop. In particular no first receipt,
selected labels, or charge inequality for the first phase is assumed. -/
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


def Following (a : Recipe .rect (2*K) (4*K+1)) (reject ret : Nat)
    (right gap start more : Program) (no fuel deg extra : Nat) : Prop :=
  let e := landing a program reject ret right gap start
  let m := assembled a program e right
  ∀ tail pre₀, Census.Together a program reject ret m gap tail false pre₀ more no →
    Wired a program reject ret e right gap tail pre₀ no →
    Future a program reject ret m gap tail fuel deg extra pre₀ no

theorem nextOnly (impl : ∀ k, 0<k → ∃ (a : Recipe .rect (2*k) (4*k+1)) (reject ret : Nat)
    (right gap start more : Program) (no fuel deg extra : Nat),
      128≤header a.tab ∧ threshold a extra≤fuel ∧ allowance a≤fuel ∧ 5532≤extra ∧
      Following a reject ret right gap start more no fuel deg extra) : FiveMachine.Goal := by
  apply variant
  intro k hk
  obtain ⟨a,r,t,b,g,f,m,n,c,d,X,wide,cap,first,extra,localRun⟩ := impl k hk
  obtain ⟨tail,pre,site,wire⟩ := lay a program r t b g f m n
  let e:=landing a program r t b g f
  exact ⟨a,r,t,addr e,assembled a program e b,g,tail,c,d,X,false,pre,m,n,wide,cap,site,
    driver wide first extra wire (localRun tail pre site wire)⟩

#print axioms nextOnly
end PortEpoch.Physical.Fixed
