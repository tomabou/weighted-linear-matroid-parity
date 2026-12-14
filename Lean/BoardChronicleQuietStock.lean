import PortEpochFreshRange
import BoardChronicleQuietFixed
import PortEpochSelectHooks
import PortChartGaugeYardGate
import PortArmSwept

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
open PortOwnerView (View)
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {V : Book F P} {t : Table} {x : Ctrl F P}


open PortChart.Exit.SignedSweep (ring ringFee Pulse)
open PortChart.Exit.RoundState.Rotor (Tracked)
open PortOuterDebit (put)
open BoardCalendar (Sample Log)
open ParityGuard (Closed)
open ParityPrice (Lex)
open PortChart.Exit.Reopen (bud)
variable {y z : Ctrl F P} {δ : Lex P} {e : Store F} {D : Job F P}
  {d : PortLedger.Record} {g : Awake t sc u V x}

open StencilPort (header)
open PortChart.Exit.SignedSweep (Observed runView)
open PortCue (sweptBook)
open PortOwnerView (reshape)
variable {label : Nat→Nat}

open PortChart.Exit.Chronicle (Cash Tail Journal)
open PortPrefix (Extends size diff spent)
open RoundState.Rotor (Debit)
variable {l:Log F P} {pts:List (Sample F P)}


open Selection (Owned Index)
open PortOwnerView (Fence Cached)
open PortGauge.Reroll (control controlEq)
open PortGauge.Trim.Yard (roof fence gap endBox facts vault)
open PortGauge.Trim.Yard.Files (zeroCell priceAt)
open PortEpoch.Physical.Reader.Clean (Available stripe Dense)
open PortFreshBank (Stored Loaded)
variable {xs:List Nat}

open PortChart.Exit.Sweeper (Present Plays aimed)

variable (q:AwakeToll g y z e δ)
include q

theorem AwakeToll.loaded (p:Resources g d label pts l xs) :
    PortFreshBank.Loaded t u d (q.timer l).s y xs := by
  have ar:=(q.hit.device.outcome q.reloaded.ready).1
  refine ⟨ar.plan.space,q.hit.device.saved (q.scan.saved p.stock.stored),
    p.stock.stock.toReady.layout (a:=g.X.pre.line.desk) ?_,p.stock.stock.account⟩
  change (Sweeper.sweep g.X.line).desk.shelf.axes.Perm _
  rw [q.scan.path.structural.2.2.2.1,p.paid.same]

theorem AwakeToll.present (p:Resources g d label pts l xs) :
    Present g.X.pre.line.desk e := by
  change Present (Sweeper.sweep g.X.line).desk e
  unfold Present
  rw [q.scan.path.structural.2.2.2.1]
  exact q.scan.plays.support p.present (fun _ m=>(List.mergeSort_perm _ _).mem_iff.mp (aimed m))

theorem AwakeToll.replenished (p:Owned g d label pts l xs) (legal:u.Legal)
    (off:y.index 87=0) :
    ∃tag,Owned (q.after l off) d tag (pts++[q.timer l]) ((q.timer l).s.tick δ) xs ∧
      Debit g.ready d (g.X.pre.shift δ) d (.pulse g.X) ∧
      Account u.n (q.post l) ∧ Extends V (q.post l) ∧ size V<size (q.post l) ∧
      (q.after l off).current.deficit=g.current.deficit := by
  obtain ⟨tag,b,rest⟩:=q.noBreak p.paid legal off
  have loader:=q.loaded p.toResources
  have halt:=q.cold p.toResources
  have resident:=(q.cache p).rebook (v:=(g.X.pre.shift δ).book) rfl rfl rfl
  refine ⟨tag,⟨⟨b,⟨loader.space,loader.stored,loader.stock.toReady.tick δ,loader.stock.account⟩,
    q.scan.zero p.zero,p.slotted,q.present p.toResources,(q.scan.claims g.ready.state.mounted.st p.claims).shift δ,
    p.area,q.result.trans p.empty,⟨⟨halt.raw,halt.small⟩,halt.pointer⟩,?_⟩,resident⟩,rest⟩
  apply p.limit.subset _ _ rfl
  · change (Sweeper.sweep g.X.line).desk.shelf.axes ⊆ _
    exact fun _ m=>q.scan.path.structural.2.2.2.1 ▸ m
  exact fun _ m=>m

#print axioms AwakeToll.loaded
#print axioms AwakeToll.present
#print axioms AwakeToll.replenished
end PortEpoch.Later

