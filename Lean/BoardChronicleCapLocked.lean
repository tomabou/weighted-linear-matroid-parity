import BoardChronicleCapSite
import BoardChronicleDoorEnter
import PortOwnerParcel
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

open PortChart.Exit.Chronicle (tileRequest dust AllChildren AllSeats Finished)
open PortChart.Exit.Station (forgetKey)
open PortController (grand)
open Physical.Reader (Valid)
open Selection (Secure)
variable {i k:Nat} {o:Ctrl F P} {ys:List Nat} {p:Pocket F P} {E:PortLedger.Record}
  {q:AwakeToll g y z e δ}

open PortSeat (Locked)
open PortOwnerView.Arm (Parcel stable)
open PortOwnerView.Machine (Posted)

theorem AwakeToll.lockedAt (q:AwakeToll g y z e δ) (frame:PortDeep.Frame y o g.R u.n) :
    Locked o u.n g.R g.X.book g.X.routes := by
  have c:=q.hit.device.locked q.reloaded.locked q.reloaded.stalkSmall
  have old:Locked y u.n g.R g.X.book g.X.routes:=⟨c.content,c.holds⟩
  exact old.transfer g.stalkSmall
    (fun j low _=>frame.ix j (by
      have:=g.file.bank.space.nonzero;unfold PortSeat.handle at low;omega))
    (fun j low _=>frame.ix j (by
      have a:=g.file.bank.space.nonzero
      have b:=g.file.bank.space.upper
      unfold PortSeat.depot at low;omega))

theorem AwakeToll.capShift (q:AwakeToll g y z e δ) (frame:PortDeep.Frame y o g.R u.n)
    (wide:128≤header t)
    (bank:PortDeep.Exact u.n g.R o (g.X.pre.shift δ).line.desk (g.X.pre.shift δ).book)
    {o':Ctrl F P} (after:o'.value=o.value) :
    PortDeep.Exact u.n g.R o' (q.reloaded.d.bump δ) (g.X.pre.shift δ).book ∧
    PortShadow.Signed u.n g.R o' (q.reloaded.d.bump δ) (g.X.pre.shift δ).book := by
  have a:=q.hit.device.outcome q.reloaded.ready
  have b:=frame.signed a.1 wide a.2.1
  change PortShadow.Signed u.n g.R o (q.reloaded.d.bump δ) (g.X.pre.shift δ).book at b
  constructor
  · intro j mj
    have mn:j∈(g.X.pre.shift δ).line.desk.shelf.axes:=by
      change j∈q.reloaded.X.line.desk.shelf.axes
      rw [←q.reloaded.view.shelf];exact mj
    rw [←bank _ mn,PortDeadlineMerge.key,PortDeadlineMerge.key,after]
  · intro j mj
    rw [←b _ mj,PortDeadlineMerge.key,PortDeadlineMerge.key,after]

#print axioms AwakeToll.lockedAt
#print axioms AwakeToll.capShift
end PortEpoch.Later

namespace PortEpoch.Physical.Door
open Lean.Grind ParityCode ParityMachine PortChart
open PortOwnerView.Arm (stable)
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {t:TensorBlocks.Table} {u:Input F P} {x y:Ctrl F P} {R:Nat}

set_option linter.unusedSectionVars false
theorem ListFrame.stableIx (q:ListFrame t u x y) (j:Nat) (h:stable t u R j) :
    y.index j=x.index j := by
  have b:=PortFreshBank.before t u
  unfold stable at h
  unfold positions at b
  apply q.keep _ (by omega)
  unfold PortBill.physical;omega

#print axioms ListFrame.stableIx
end PortEpoch.Physical.Door

