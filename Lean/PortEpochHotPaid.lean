import PortEpochHotTally
import BoardChronicleReleasePrepare
/-! The leading scan, exact positive cap transition, Door, structural
release, and optional recut consume one measured extension, including
bounded contiguous branch glue. -/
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

open PortBill (cost rent)
open PortResidual (tariff)
open PortDispatchLedger (kernel)
open PortDispatchSteps (total)
open RollKernel (Recipe)
open FiveBound (width)
open Selection (margin)
variable {K fuel deg n extra : Nat} {a : Recipe .rect (2*K) (4*K+1)}


open PortEpoch.Physical
open PortEpoch.Physical.Door (Ticket)
open PhaseMachine (Bill)
variable {B:Bill} {U W:Book F P}


open PortOwnerView.Arm
variable {e₀:Nat} {q:AwakeToll g y z e δ} {j i k:Nat}
  {keys owners:List Nat} {ticks:List Ticket} {rr:Roster}
  {X:ForestLine.Executable.Frontline F P} {w:Books P}

theorem AwakeToll.fusedPay (q:AwakeToll g y z e δ) (l:Log F P)
    (a:Recipe .rect (2*K) (4*K+1)) (extra deg:Nat) (same:t=a.tab)
    (room:hotThreshold a extra≤total a fuel)
    (legal:u.Legal) (ext:Extends (q.post l) W) (up:V.resets+j≤W.resets)
    (scan:physical u.n+(Door.rail u keys ticks rr X w k owners).length+1≤
      (diff (spent u.n W) (spent u.n V)).scan)
    (latch:e₀≤Recut.surcharge a * cost (diff (spent u.n W) (spent u.n V))
      (rent u.n (kernel a u.n)))
    {lag units : Nat}
    (before:lag≤margin t*(physical u.n*width u.n)+(tollFee t u.n g.X + (1320*physical u.n+92)+3))
    (seen:units≤owners.length) :
    lag + DensePair.fee u.n + 1328*physical u.n + Door.listFee u.n keys.length +
      Doorway.bill t u.n keys.length units ticks.length +
      restock u.n + Door.pulseFee a u.n j + rate u.n owners.length +
      settleCutsFee u.n + Recut.shrinkFee t u.n + e₀ + 100000*physical u.n ≤
    cost (diff (spent u.n W) (spent u.n V)) (tariff a fuel deg u.n) := by
  have fee:=q.hotPay l a extra deg same room legal ext up scan latch
  have pos:=Nat.lt_of_lt_of_le legal.1 legal.2.1
  have bill:=hotTally a pos keys.length units ticks.length owners.length j seen
  change DensePair.fee u.n + 1328*physical u.n + Door.listFee u.n keys.length +
       Doorway.bill a.tab u.n keys.length units ticks.length + restock u.n +
       Door.pulseFee a u.n j + rate u.n owners.length + settleCutsFee u.n +
       Recut.shrinkFee a.tab u.n + 100000*physical u.n ≤ _ at bill
  rw [←same] at bill
  omega
#print axioms AwakeToll.fusedPay
end PortEpoch.Later

