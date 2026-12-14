import PortEpochBirthStash
import BoardChronicleRecutStamp

namespace PortEpoch.Later.Selection
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key read
open PortBill (physical)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Desk Shelf)
open PortLaunch.Records (ptr)
open PortRole (bank Words)
open PeelArray (Block)
open PortScanTariff (packet)
open PortZero
open PortStrips
open PortRefresh (Plan Prices Filled)
open PortOwnerView (AwakeView)
open PortPrefix (Book)
open PortRoster (Roster)
open FiveStore (Store eval)
open FiveBound (width)
open ParityGuard (Role covered)
set_option maxHeartbeats 2400000
set_option maxRecDepth 7200
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z v : Ctrl F P} {t : Table}
  {i j k n A B T R p X Y d₀ : Nat} {xs ys zs : List Nat} {a d : Desk F P}
  {V : Book F P} {s : Store F} {r : Roster} {ms ds : Nat→Option Nat}


open PortScanArena (Arena Protected mark)
open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files (priceAt rootCell)
open PortChart.Exit (Books)
open PortArm.Donor (Tagged)
open PortRefresh (queue heap)
open PortDeadlineMerge (key)
variable {num past : Nat→Nat} {w : Books P}

open PortController (step program join)
open PortSplitPC (chunk)
variable {full start p₀ : Program} {quiet pi pp cross lag : Nat} {c : Cmd} {d₁:Check}
open PortOwnerView (Cached Fence)
open PortLedger (Record)
open BoardCalendar (Sample Log)
variable {E:Record} {label:Nat→Nat} {pts:List (Sample F P)} {l:Log F P}
  {g:Awake t sc u V x} {W:Book F P}
open RollKernel (Recipe)
open PortTracked (body)
variable {K fuel deg extra reject ret final : Nat} {price:Cmd} {mid gap tail site piStart crossStart:Program}
  {a₀:Recipe .rect (2*K) (4*K+1)}
open PortChart.Exit.Chronicle (command)
open PortEpoch.Physical.Recut (routine routineFee observed Printed ordinaryRun)
open PortClockShift (pair)
open ForestLine.Executable (Frontline Cutout)
variable {D:Record} {label':Nat→Nat} {f:Frontline F P} {cut:Cutout} {s₁ s₂:Store F} {p₁ p₂:Nat}

open PortChart.Exit.Chronicle (Action Patch reward)
open PortEpoch.Physical.Recut (note paidLayers recorded layers stage)
open PortPulseRetire (retired)
open PortPrefix (size Extends)

/-- Every ordinary contraction physically writes at least one rank
    edit.  Its own debit already absorbs the selection code, so no zero
    scan receipt or synthetic Store read is inserted. -/
theorem billPress (V : Book F P) (n : Nat) (s:Store F) (a d:Desk F P)
    (ds:Nat→Option Nat) (c:Cutout) (k p q:Nat)
    (stem:∃r,a.s.before c=some r)
    (pay:reward E=reward D+2*(c.keys a.s.g.block).length+2) :
    let W:=Physical.Recut.note V n s a d ds c k p q
    Action n D E V W ∧ size V<size W ∧ W.log.outer=V.log.outer := by
  dsimp only
  have paid:=paidLayers n s a d ds c k
  have paid':Patch (1+2*(c.keys a.s.g.block).length) (physical n) (layers n s a d ds c k):=
    ⟨paid.amount, Nat.le_trans paid.graft (Nat.zero_le _), paid.routine⟩
  obtain ⟨r,yes⟩:=stem
  have log:=Physical.Recut.recorded V n s a d ds c k p q
  refine ⟨paid'.dispatch (by omega) ?_ log ?_ ?_ ?_,?_,?_⟩
  all_goals
    try unfold size; rw [log,List.length_append,layers,yes,List.length_append]
    unfold Physical.Recut.note PortPulseRetire.retired Physical.Recut.stage
    rw [yes]
    first |rfl|change _ < V.log.edits.length+(1+_)+V.log.queries.length+V.log.outer.length+V.log.inner.length;omega

#print axioms billPress
end PortEpoch.Later.Selection

