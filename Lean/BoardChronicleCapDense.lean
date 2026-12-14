import BoardChronicleCapStart
import PortOwnerDenseFrame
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


open Selection (SetDown)
open PortController (step)
variable {full:Program} {a:Nat} {w o₁:Ctrl F P} {ask:Nat→Bool}


open PortOwnerView.Arm hiding stripe
open PortSeat (Locked)
open PortGauge.Trim.Yard.Files.Repair.Rise (Slotted)

def preDense (t:Table):= DensePair.command t ;;ₚ preDoor t

structure Banded (q:AwakeToll g y z e δ) (w:Ctrl F P) (k:Nat)
    (xs:List Nat) (ask:Nat→Bool) : Prop where
  opened : ∃o' o₁,Enumerated q o' o₁ w k xs ask
  available : Available t u g.R w (forgetKey (g.X.pre.shift δ).book k)
  empty : w.result=[]
  slot : Slotted u.n (g.X.pre.shift δ).book g.num
  strips : PortStrips.Board t u g.R (q.reloaded.d.bump δ) w
  flags : Flags t u g.bid g.X.pre.line w

theorem ReleaseSite.written (r:ReleaseSite q l o d i ys k p E)
    (prior:Secure g d label pts l (i::ys)) (legal:u.Legal) (frame:PortDeep.Frame y o g.R u.n) :
    ∃o',Runs sc u (DensePair.command t) o o' (DensePair.fee u.n) ∧
      DensePair.Wrote o o' (stripe u.n g.R+2*k)
        (g.X.book.link k).1 (g.X.book.link k).2 ∧
      Available t u g.R o' (forgetKey (g.X.pre.shift δ).book k) ∧
      Valid t u g.R o' e g.r (g.X.pre.shift δ).book (q.reloaded.d.bump δ) g.ds g.num g.past ∧
      Cached o' (physical u.n) g.R (vault u.n g.R) g.X.book ∧
      Locked o' u.n g.R g.X.book g.X.routes ∧
      Stored t u o' (i::ys) ∧
      o'.index (zeroCell g.R (physical u.n))=priceAt (vault u.n g.R) g.num k := by
  have mk:k∈g.X.book.cs:=r.release.mature.1
  have sz:=prior.valid legal mk
  have sm:2*k+1<physical u.n:=by omega
  have lo:=r.file.bank.space.nonzero
  have hi:=r.file.bank.space.upper
  have big:=Nat.mul_le_mul_left (physical u.n) lo
  rw [Nat.mul_comm (physical u.n) 64] at big
  have ll:=PortFreshBank.before t u
  have low:=PortGauge.Trim.Yard.low r.file.plan.space
  have ct:=controlEq t u.n
  have area:=prior.area
  let car:TrimCarrier t u g.R o e g.r (g.X.pre.shift δ).book (q.reloaded.d.bump δ) g.ds g.num g.past:=
    ⟨r.file.plan,r.file.live,r.file.tags,r.file.reg,r.file.bank.toHome⟩
  have old:=q.cold prior.toResources
  have prior':Available t u g.R o (g.X.pre.shift δ).book :=
    ⟨⟨(old.toDense.move (y:=o) (fun j l₀ _=>frame.ix j (by unfold stripe at l₀;omega))).raw,
      old.small⟩,(frame.ix _ (by omega)).trans old.pointer⟩
  obtain ⟨o',run,wr,cold⟩:=DensePair.commandRun sc car mk sm r.ptr prior' area
  have keep (j:Nat) (large:49≤j) (away:j<stripe u.n g.R ∨ stripe u.n g.R+physical u.n≤j) :
      o'.index j=o.index j:=wr.keep _ (by omega) (by omega) (by omega)
  refine ⟨o',run,wr,cold,wr.ready r.file sm,?_,?_,?_,?_⟩
  · apply r.cache.keep (by omega) g.file.bank.link
    intro j m
    unfold PortOwnerView.Fence PortOwnerView.index at m
    exact keep _ (by omega) (by unfold stripe;omega)
  · apply (q.lockedAt frame).transfer g.stalkSmall
    · intro j a b
      unfold PortSeat.handle at a b
      exact keep j (by omega) (by unfold stripe;omega)
    intro j a b
    unfold PortSeat.depot at a b
    exact keep j (by omega) (by unfold stripe;omega)
  · exact r.queue.stored.keep (fun j _ _=>keep j (by omega) (by unfold stripe;omega))
  exact (keep _ (by unfold zeroCell;omega) (by unfold zeroCell stripe;omega)).trans r.ptr

#print axioms ReleaseSite.written
end PortEpoch.Later

