import BoardChronicleCapCarry
import BoardChronicleReleasePrepare
import PortOwnerParcelTurn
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


open PortBatchArchive (Banks)
open ForestLine.Executable (Frontline)


open PortEpoch.Physical.Door (Ticket)
open PortChart.Exit.Doorway (Staged Sites sites)
open Selection (Band)
open PortOwnerView (Paired)



open PortEpoch.Physical
open PortEpoch.Physical.Door (locker)
open PortScanArena (Arena mark)
open PortRoster (Shows)
open PortDeep (priced)
open RollKernel (Recipe)
variable {v m:Ctrl F P} {s₁:Store F} {ticks:List Ticket} {K:Nat}

theorem AwakeToll.advancedSt (q:AwakeToll g y z e δ) :
    Station sc u (g.X.pre.shift δ).line (g.X.pre.shift δ).book :=
  q.reloaded.ready.state.mounted.st.advance q.hit.event.closed q.hit.event.timed q.hit.event.pos

def Dressed (q:AwakeToll g y z e δ) (k:Nat) (xs:List Nat) (v m:Ctrl F P) :=
  PortOwnerView.Arm.Primed t u g.R k v m e g.r (g.X.pre.shift δ).book (q.reloaded.d.bump δ)
    g.ds g.X.routes g.num g.past xs (g.X.pre.shift δ).line sc q.advancedSt

theorem Banded.polish (h:Banded q w k xs ask) (area:control t u.n+17≤g.R)
    (wide:128≤header t)
    (st:PortChart.Exit.Doorway.Staged t u g.R w v e g.r g.X.pre.line g.X.book g.X.routes g.X.pages
      (q.reloaded.d.bump δ) g.ds g.num g.past δ k ticks) :
    ∃m,Runs sc u (PortOwnerView.Arm.prepare t) v m (restock u.n) ∧
      Dressed q k xs v m ∧ Collar g δ k m := by
  obtain ⟨a,b,c,d⟩:=h.proceed area st
  obtain ⟨m,run,prime⟩:=PortOwnerView.Arm.prepareRun q.advancedSt wide st.ready b
    (q.reloaded.view.bump δ) c d
  have big:=b.arena.above
  have low:=PortFreshBank.before t u
  have ctl:=controlEq t u.n
  refine ⟨m,run,prime,a.copy (fun j h hh _=>prime.low j (by omega) (by omega))
    (prime.low _ (by omega) (by omega)) ?_ ?_ prime.result⟩
  · intro j h hh
    unfold PortStrips.base at h
    unfold PortStrips.output at hh
    exact prime.low j (by omega) (by omega)
  intro j l _
  exact prime.upper j (by unfold stripe at l;omega)

theorem Dressed.side (r:Dressed q k xs v m) :
    Shows (physical u.n) g.r false g.X.pre.line.desk.shelf.rows g.X.pre.line.desk.shelf.cols := by
  unfold Dressed at r
  have eq:(priced (q.reloaded.d.bump δ) (g.X.pre.shift δ).book).shelf=g.X.pre.line.desk.shelf:=
    q.reloaded.view.shelf
  rw [←eq]
  exact r.arrived.plan.sides

theorem Dressed.turn (r:Dressed q k xs v m)
    (a₀:Recipe .rect (2*K) (4*K+1)) (eq:t=a₀.tab)
    (mk:k∈g.X.book.cs) (pay:g.X.book.falling g.X.pre.line.desk g.X.pre.line.mark k=true)
    (st:PortChart.Exit.Doorway.Staged t u g.R w v e g.r g.X.pre.line g.X.book g.X.routes g.X.pages
      (q.reloaded.d.bump δ) g.ds g.num g.past δ k ticks) :
    ∃z₁ s₁ j,Runs sc u (PortEpoch.Physical.Door.pulseCmd a₀) m z₁
        (PortEpoch.Physical.Door.pulseFee a₀ u.n j) ∧
      Schur.Trail u.n e (g.X.book.link k).1 (g.X.book.link k).2 (g.X.book.stalk k) s₁ j ∧
      PortEpoch.Physical.Door.Switched t u g.R s₁ m z₁ g.X.book k g.r ∧
      (z₁.index 36≠0 ↔ ForestLine.Touch (RebuildRetire.retired
        (q.reloaded.ready.state.mounted.st.shiftBoard δ) k mk).M
        (Schur.parent g.X.pre.line g.X.book k) (Schur.gate g.X.pre.line g.X.book k)) := by
  subst t
  have side:=r.side
  unfold Dressed at r
  have sizes:=r.stage.home.interval mk
  have low:=PortFreshBank.before a₀.tab u
  have hi:=r.stage.arena.above
  have lowR:=PortGauge.Trim.Yard.low r.stage.space
  have upper:=g.file.bank.space.upper
  have bigN:=g.file.bank.space.nonzero
  have bound:∀i∈g.X.pre.line.desk.shelf.axes,i<physical u.n:=by
    intro i mi
    apply r.stage.bound
    change i∈q.reloaded.d.shelf.axes
    rw [q.reloaded.view.shelf]
    exact mi
  exact PortEpoch.Physical.Door.pulseRun a₀ q.reloaded.ready.state.mounted.st mk pay
    q.reloaded.ready.state.mounted.stock.cab δ q.scan.real side bound r.arrived.live
    r.stage.space r.stage.arena r.arrived.plan.encoded ((r.keep _ (by decide)).trans st.markAt)
    r.stage.ticket (r.stage.home.data k mk) (by omega) (by omega)
    (r.stated st.stated).stem (r.stated st.stated).gate

#print axioms Banded.polish
#print axioms Dressed.turn
end PortEpoch.Later

