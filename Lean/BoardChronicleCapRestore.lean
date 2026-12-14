import BoardChronicleCapPrime
import BoardChronicleCapHold
import PortOwnerPainted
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


open RebuildRetire (retired)
open PortEpoch.Physical.Schur (retireRoster)
open PortSeat (Locator)
open PortOwnerView (Floor)
variable {v₁ z₁:Ctrl F P} {j:Nat} {bill:List Nat}
set_option maxHeartbeats 5000000
abbrev dropped (g:Awake t sc u V x) (k:Nat) :=
  retireRoster g.r (g.X.book.link k).1 (g.X.book.link k).2

structure Restored (r:ReleaseSite q l o d i ys k p E) (v₁ z₁:Ctrl F P)
    (s₁:Store F) (j:Nat) (bill:List Nat) : Prop where
  trail : Schur.Trail u.n e (g.X.book.link k).1 (g.X.book.link k).2 (g.X.book.stalk k) s₁ j
  band : Collar g δ k v₁
  loc : Locator v₁ u.n g.R
  deep : PortDeep.Exact u.n g.R v₁ g.X.pre.line.desk (g.X.pre.shift δ).book
  signed : PortShadow.Signed u.n g.R v₁ g.X.pre.line.desk (g.X.pre.shift δ).book
  ready : PortClip.Live t u s₁ v₁
  en : PortRoster.Encoded t u (dropped g k) v₁
  parcel : Parcel t u g.R k v₁ (g.X.pre.shift δ).book
    (priced (q.reloaded.d.bump δ) (g.X.pre.shift δ).book)
    g.ds g.X.routes g.num g.past (i::ys)
  painted : Station.Painted t g.R (i::ys) (dropped g k) s₁ v₁ z₁ g.num g.past bill sc u
    g.X.pre.line (g.X.pre.shift δ).book k
    (retired (q.reloaded.ready.state.mounted.st.shiftBoard δ) k r.release.mature.1)
    (2*i) (2*i+1) g.X.routes p

def restoreCmd (A:Recipe .rect (2*K) (4*K+1)) :=
  (PortOwnerView.Arm.prepare A.tab ;;ₚ Door.pulseCmd A) ;;ₚ PortOwnerView.Arm.restore A.tab

theorem ReleaseSite.recover (r:ReleaseSite q l o d i ys k p E)
    (prior:Band g d label pts l (i::ys)) (legal:u.Legal) (wide:128≤header t)
    (A:Recipe .rect (2*K) (4*K+1)) (eq:t=A.tab)
    (loc:Locator v u.n g.R) (h:Banded q w k (i::ys) ask)
    (st:PortChart.Exit.Doorway.Staged t u g.R w v e g.r g.X.pre.line g.X.book g.X.routes g.X.pages
      (q.reloaded.d.bump δ) g.ds g.num g.past δ k ticks) :
    ∃v₁ z₁ s₁ j bill,Runs sc u (restoreCmd A) v z₁
      (restock u.n+Door.pulseFee A u.n j+PortOwnerView.Arm.rate u.n (List.length bill)) ∧
      Restored r v₁ z₁ s₁ j bill := by
  subst t
  obtain ⟨m,load,prime,tag⟩:=h.polish prior.area wide st
  obtain ⟨v₁,s₁,j,run,path,probe,bit⟩:=prime.turn A rfl r.release.mature.1 r.release.mature.2.1 st
  have side:=prime.side
  unfold Dressed at prime
  have parcel:=prime.stage.pulse probe
  obtain ⟨live,_,_,en,cost,_⟩:=probe.ready
  have leg:=st.length
  have a:=prime.stage.tall
  have upper:=g.file.bank.space.upper
  have lo:=g.file.bank.space.nonzero
  have big:=Nat.mul_le_mul_left (physical u.n) lo
  rw [Nat.mul_comm (physical u.n) 64] at big
  have stated:=probe.stated prime.stage.arena (prime.stated st.stated)
    (by unfold locker;omega) (by rw [PortOwnerView.Arm.length];omega)
  obtain ⟨z₁,bill,restore,paint⟩:=r.release.paintedRun q.hit.event rfl q.reloaded.mirror
    (fun _=>r.names) prime.alias prior.pairing parcel live en side stated bit
  refine ⟨v₁,z₁,s₁,j,bill,(load.seq run).seq restore,path,
    tag.via legal prior.area prime.stage.arena probe,?_,?_,?_,live,en,parcel,paint⟩
  · apply loc.transport
    intro j b c
    unfold PortSeat.table at b
    unfold PortSeat.handle at c
    exact (probe.high prime.stage.arena (by unfold locker;omega) (by omega)).trans
      (prime.upper _ (by omega))
  · intro j mj
    unfold PortDeadlineMerge.key
    rw [cost]
    exact prime.deep _ mj
  intro j mj
  unfold PortDeadlineMerge.key
  rw [cost]
  exact prime.signed _ mj

#print axioms ReleaseSite.recover
end PortEpoch.Later

