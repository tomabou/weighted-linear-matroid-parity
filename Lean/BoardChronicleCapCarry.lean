import BoardChronicleCapBanded
import BoardChroniclePostBand
import PortDoorStaged
import PortDoorSites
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


theorem ReleaseSite.supply (r:ReleaseSite q l o d i ys k p E)
    (prior:Band g d label pts l (i::ys)) (legal:u.Legal) :
    Sites q.reloaded.ready.state k ∧ Sweeper.Match g.X.pre.line.desk e ∧
    g.X.pre.line.desk.shelf.axes.length≤32*u.n := by
  have hist:=prior.paid.active.sweep q.scan.path
  have n:g.X.book.cs.length≤2*grand u:=
    hist.hist.place.bound hist.hist.valid.final q.reloaded.ready.state.mounted.st.escrow.unique
  have h:=q.reloaded.ready.state
  have eq:g.X.pre.line.desk.shelf.axes.length=2*(grand u+g.X.book.cs.length):=
    RoundState.countAxes h.mounted.st h.even
  have dim:=(PortBill.dimensions legal.1 legal.2.1).2
  rw [←PortEpoch.dimension u] at dim
  unfold physical at dim
  exact ⟨sites r.release q.hit.event rfl,q.scan.real.1,by omega⟩

structure Collar (g:Awake t sc u V x) (δ:Lex P) (k:Nat) (z:Ctrl F P) : Prop where
  available : Available t u g.R z (forgetKey (g.X.pre.shift δ).book k)
  empty : z.result=[]
  slot : Slotted u.n (g.X.pre.shift δ).book g.num
  strips : PortStrips.Board t u g.R g.X.pre.line.desk z
  flags : Flags t u g.bid g.X.pre.line z

namespace Collar
variable {v:Ctrl F P}

theorem copy (h:Collar g δ k z)
    (small:∀i,header t≤i→i≤PortFreshBank.top t u+1→i<queueBase t u∨positions t u≤i→v.index i=z.index i)
    (ctrl:v.index (control t u.n+17)=z.index (control t u.n+17))
    (strips:PortStrips.Preserved u.n g.R z v)
    (cold:∀j,stripe u.n g.R≤j→j<stripe u.n g.R+physical u.n→v.index j=z.index j)
    (endp:v.result=z.result) : Collar g δ k v := by
  have low:=PortFreshBank.before t u
  have end₀ : extent t u=positions t u+ParityPriceDigits.count u := rfl
  have end₁ : queueBase t u=PortChart.flags t u.n+ParityPriceDigits.count u := rfl
  have end₂ : PortChart.flags t u.n=archive t u.n+6 := rfl
  have end₃ : PortFreshBank.top t u=extent t u+physical u.n+1+PortFreshBank.cap u:=rfl
  have end₄ : positions t u=queueBase t u+2*physical u.n:=rfl
  refine ⟨⟨h.available.toDense.move cold,ctrl.trans h.available.pointer⟩,
    endp.trans h.empty,h.slot,h.strips.copy strips,?_⟩
  refine ⟨h.flags.tracked.move ?_ ?_,h.flags.manifest.move ?_,?_⟩
  · intro i m;exact small _ (by omega) (by omega) (.inl (by omega))
  · intro i m;exact small _ (by omega) (by omega) (.inr (by omega))
  · intro i e f;exact small _ (by omega) (by omega) (.inl (by omega))
  rw [small _ (by omega) (by omega) (.inl (by omega))]
  exact h.flags.room

theorem hop (h:Collar g δ k z) (area:control t u.n+17≤g.R)
    (same:∀j,header t≤j→j<(vault u.n g.R+8*(physical u.n*physical u.n))→v.index j=z.index j)
    (endp:v.result=z.result) : Collar g δ k v := by
  have hi:=g.file.bank.space.upper
  have lo:=g.file.bank.space.nonzero
  have low:=PortGauge.Trim.Yard.low g.file.plan.space
  have ct:=controlEq t u.n
  have big:=Nat.mul_le_mul_left (physical u.n) lo
  rw [Nat.mul_comm (physical u.n) 64] at big
  refine h.copy (fun _ a _ _=>same _ a (by omega))
    (same _ (by omega) (by omega)) ?_ ?_ endp
  · intro j a b
    unfold PortStrips.base at a
    unfold PortStrips.output at b
    exact same _ (by omega) (by omega)
  intro j a b;unfold stripe at a b
  exact same _ (by omega) (by omega)

end Collar

variable {v:Ctrl F P} {ticks:List Ticket}

theorem Banded.dress (h:Banded q w k xs ask) : Collar g δ k w := by
  have eq:(q.reloaded.d.bump δ).shelf=g.X.pre.line.desk.shelf:=q.reloaded.view.shelf
  have p:=h.strips
  refine ⟨h.available,h.empty,h.slot,⟨p.pos,?_,?_,?_,?_,p.rows,p.cols⟩,h.flags⟩
  · rw [←eq]; exact p.B
  · rw [←eq]; exact p.D
  · rw [←eq]; exact p.N
  rw [←eq]; exact p.E

theorem Banded.proceed (h:Banded q w k xs ask)
    (area:control t u.n+17≤g.R)
    (st:PortChart.Exit.Doorway.Staged t u g.R w v e g.r g.X.pre.line g.X.book g.X.routes g.X.pages
      (q.reloaded.d.bump δ) g.ds g.num g.past δ k ticks) :
    Collar g δ k v ∧
    Parcel t u g.R k v (g.X.pre.shift δ).book (q.reloaded.d.bump δ) g.ds g.X.routes g.num g.past xs ∧
    PortDeep.Exact u.n g.R v (g.X.pre.shift δ).line.desk (g.X.pre.shift δ).book ∧
    PortShadow.Signed u.n g.R v (g.X.pre.shift δ).line.desk (g.X.pre.shift δ).book := by
  obtain ⟨_,_,first⟩:=h.opened
  have eq: (q.reloaded.d.bump δ).shelf=(g.X.pre.shift δ).line.desk.shelf:=q.reloaded.view.shelf
  refine ⟨h.dress.hop area st.stable st.res,first.supplied.reprice st.ready ?_,?_,?_⟩
  · intro j m
    have :=PortFreshBank.before t u
    exact st.stable j (by have :=m.1;omega) m.2.1
  · intro j m
    exact st.deep j (by rw [eq];exact m)
  intro j m; exact st.signed j (by rw [eq];exact m)

#print axioms ReleaseSite.supply
#print axioms Collar.copy
#print axioms Banded.proceed
end PortEpoch.Later

