import PortEpochMerge
import PortChartGaugeFileReady
import PortShadowStamp
import PortSeatHooks
import PortSeatLocate
/-! The old word storage is used only as a logical derivation of the
radix identity, not as a parameter of any emitted machine command. -/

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
structure Accept (t : TensorBlocks.Table) (sc : Scalars P) (u : Input F P) (R : Nat) (x : Ctrl F P)
    (h : Harvest F P) (s : FiveStore.Store F) (rr : Roster)
    (routes : Nat→List Nat) (f past : Nat→Nat) : Prop where
  contact : h.Contact sc u
  busy : h.Busy u
  archive : ∃ storage : Nat→Nat→List Nat,Library u h.front h.ledger routes storage ∧
    h.diary=signedNotes h.front.desk h.front.mark (indexWords h.front h.ledger storage)
  ready : PortGauge.Trim.Yard.Files.Repair.Ready t u R x s rr h.ledger h.front.desk h.front.mark f past
  hooks : PortSeat.Hooks x u.n R h.ledger routes
  loc : PortSeat.Locator x u.n R
  win : (x.index 106,x.index 107)=(h.v,h.z)

structure Frame (t : TensorBlocks.Table) (u : Input F P) (x y : Ctrl F P) : Prop extends Same x y where
  same : ∀i,i<10∨49≤i→i<queueBase t u∨queueBase t u+2*physical u.n≤i→
    i≠control t u.n+15→i≠control t u.n+16→y.index i=x.index i

structure Made (t : TensorBlocks.Table) (u : Input F P) (R : Nat) (x y : Ctrl F P)
    (h : Harvest F P) (s : FiveStore.Store F) (rr : Roster)
    (routes : Nat→List Nat) (f past : Nat→Nat) : Prop where
  ready : PortGauge.Trim.Yard.Files.Repair.Ready t u R y s rr h.ledger h.front.desk h.front.mark f past
  hooks : PortSeat.Hooks y u.n R h.ledger routes
  loc : PortSeat.Locator y u.n R
  old : y.index (control t u.n+15)=R+282*physical u.n
  ptr : y.index (control t u.n+16)=PortStrips.base u.n R
  selected : ∃ L,L.Perm h.walk ∧ Block y.index (queueBase t u) L ∧ y.index 22=L.length
  frame : Frame t u x y


end PortEpoch.Physical.Reader

