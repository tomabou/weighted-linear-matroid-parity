import PortStripsRound
import PortGrowthPC
import PortStripsRiseGap
import PortShadowWorldGap
import PortChartGaugeRiseBorn
import PortChartGaugeRisePark
import PortChartGaugeRiseTick
import BoardChronicleFirst
/-! The historical routes must coincide with the semantic atlas, not just with
some unrelated representation that could be chosen after the crossing. -/
namespace PortArchiveRoute
open PortStrips (Node Reach scratch stash stashRun mount resume resumeFee startFee land)
open PortGrowth (Steady Shift)
open PortSeat (Locator Locked)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortGauge.Trim.Yard (vault)
open PortWorld
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key Word sweep
open PortBill (physical)
open PortRecordBank (Trees)
open PortScanArena (Arena Protected mark)
open TensorBlocks (Table)
open StencilPort (header)
set_option maxHeartbeats 2600000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd} {prior : Request t price D x}
open PortRoster (Roster)
open ForestLine.Executable (Desk Frontline)
open PortClip (Circuit noted pending)
open BoardCalendar (Log)
open PortChart.Exit (Books)
open PortChart.Exit.Sweeper (Clear)
open PortPulse (Archive)
open PortPivot (Bid)
open FiveStore (Store)
open PortLedger (Record)
open PortRole (Words)
open PortRefresh (Plan Prices)
open PortScanTariff (packet)
open PortLaunch.Records (ptr)
open ParityGuard (Closed)
variable {u : Input F P} {R : Nat} {r : Roster} {a : Desk F P} {d : Bid}
  {z₀ : Record} {q : Log F P} {sc : Scalars P}
  {L : Type} {A : L→Nat→F} {rs : List L} {E xs : List Nat} {f : Frontline F P}
  {v : PortPrefix.Book F P} {s : Store F} {S : Labels} {w : Books P} {archive : Archive}


open PortRefresh (Filled)
open PortDeadlineMerge (key)
open PortRole (bank)
open PortZero (post)
variable {i j : Nat}

open PortOrder (contact Branch)
open PortClockShift (pair Stable)
open PortChart.Replay (jumped hop hopRun)
open PortClip (capture)

open BoardCalendar (Sample)
open PortLedger (UniqueIn)
open ParityPrice (Lex)
open PortRefresh (task period)
variable {δ : Lex P}
open PortAtlas (Cycle)
variable {c b : Cycle F P} {prev cur later : PortPrefix.Book F P}
open PortGauge.Trim.Yard.Files.Repair (Ready)
open PortGauge.Trim.Yard.Files.Repair.Rise (Slotted)
open PortStrips (Parked State)
variable {addr past : Nat→Nat} {routes : Nat→List Nat} {storage : Nat→Nat→List Nat}

structure Stock (t : Table) (D : Job F P) (R : Nat) (s : Store F)
    (x : Ctrl F P) (r : Roster) (c : Cycle F P) : Prop where
  chart : ∃ routes storage, PortEpoch.Charts D c.line c.purse routes storage ∧
    Locked x D.u.n R c.purse routes
  locator : Locator x D.u.n R
  files : ∃addr past,Ready t D.u R x s r c.purse c.desk c.line.mark addr past ∧
    Slotted D.u.n c.purse addr

theorem Stock.start (p : Ready t D.u R x s r c.purse c.desk c.line.mark addr past)
    (loc : Locator x D.u.n R) (e : c.purse.cs=[]) (m : PortEpoch.Complete D c) :
    Stock t D R s x r c := by
  obtain ⟨routes,storage,chart⟩ := m
  exact ⟨⟨_,_,chart,.blank e⟩,loc,addr,past,p,fun _ a=>by rw [e] at a;contradiction⟩

theorem Stock.jump (g : Stock t D R s x r c) (pc : Nat) :
    Stock t D R s (jump x pc) r c := by
  obtain ⟨⟨routes,storage,chart,lock⟩,loc,addr,past,p,sl⟩ := g
  exact ⟨⟨_,_,chart,⟨lock.content,lock.holds⟩⟩,⟨loc.route,loc.support⟩,addr,past,p.jump pc,sl⟩

#print axioms Stock.start
#print axioms Stock.jump

end PortArchiveRoute
