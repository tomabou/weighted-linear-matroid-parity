import BoardChronicleCapLocked
import PortOwnerDeparture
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

open PortOwnerView.Arm (Parcel stable depart)
open PortOwnerView.Machine (Posted release)
open PortEpoch.Physical.Door (listCmd listFee ListFrame Tableau listRun)

def preDoor (t:Table):= release t ;;ₚ listCmd t

structure Enumerated (q:AwakeToll g y z e δ) (o o₁ w:Ctrl F P) (k:Nat)
    (xs:List Nat) (ask:Nat→Bool) : Prop where
  posted : Posted t u g.R o o₁ e g.r (g.X.pre.shift δ).book
    (forgetKey (g.X.pre.shift δ).book k) (q.reloaded.d.bump δ) g.ds g.num g.past
  parcel : Parcel t u g.R k o₁ (g.X.pre.shift δ).book (q.reloaded.d.bump δ) g.ds
    g.X.routes g.num g.past xs
  list : ListFrame t u o₁ w
  panel : Tableau t u g.R w e g.r g.X.pre.line g.X.book g.X.routes g.X.pages
    (q.reloaded.d.bump δ) g.ds g.num g.past δ k ask

theorem ReleaseSite.enumerate (r:ReleaseSite q l o d i ys k p E)
    (frame:PortDeep.Frame y o g.R u.n) (wide:128≤header t)
    (bank:PortDeep.Exact u.n g.R o (g.X.pre.shift δ).line.desk (g.X.pre.shift δ).book) :
    ∃ask o₁ w,Runs sc u (preDoor t) o w
      (1328*(physical u.n)+listFee u.n (g.X.book.cs.reverse.filter ask).length) ∧
      Enumerated q o o₁ w k (i::ys) ask := by
  obtain ⟨o₁,exec,st,package⟩:=depart r.release q.hit.event rfl r.file
    q.reloaded.view.shelf r.cache (q.lockedAt frame) r.queue.stored r.ptr
  obtain ⟨a,b⟩:=q.capShift frame wide bank st.val
  obtain ⟨ask,w,run,world,panel⟩:=listRun q.reloaded.ready.state.toRoundInvariant
    q.reloaded.view st.ready (package.floor.rebook rfl rfl rfl) package.cached.door
    r.release.mature.1 r.release.mature.2.1 package.ticket package.locked.content a b
  exact ⟨ask,o₁,w,exec.seq run,st,package,world,panel⟩

#print axioms ReleaseSite.enumerate
end PortEpoch.Later
