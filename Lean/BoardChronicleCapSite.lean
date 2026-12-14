import BoardChronicleQuietStock
import BoardChronicleQuietHome
import BoardChroniclePalette
import BoardChronicleMass
import PortEpochDoorFinal
import PortEpochDoorAccess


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

/-- The fresh cut label is read from the *actual* FIFO; even a cold
release has a spare, and no operation pops it unless it recuts. -/
structure ReleaseSite (q:AwakeToll g y z e δ) (l:Log F P) (o:Ctrl F P)
    (d:PortLedger.Record) (i:Nat) (ys:List Nat) (k:Nat) (p:Pocket F P)
    (E:PortLedger.Record) : Prop where
  hot : y.index 87≠0
  branch : o.index 87=1
  queue : PortFreshBank.Loaded t u d (q.timer l).s o (i::ys)
  names : (q.timer l).s.FreePair (2*i) (2*i+1)
  release : RoundState.Release (g.ready.before q.closed).state (q.timer l).s δ (2*i) (2*i+1) k p
  file : Valid t u g.R o e g.r (g.X.pre.shift δ).book (q.reloaded.d.bump δ) g.ds g.num g.past
  cache : Cached o (physical u.n) g.R (vault u.n g.R) g.X.book
  ptr : o.index (zeroCell g.R (physical u.n))=priceAt (vault u.n g.R) g.num k
  key : o.index (priceAt (vault u.n g.R) g.num k+2)=k
  tiles : dust E+(tileRequest u g.X.pre.line g.X.book g.X.routes g.X.pages k).units.length≤dust d
  size : (tileRequest u g.X.pre.line g.X.book g.X.routes g.X.pages k).units.length≤grand u
  all : AllChildren g.X.book k d E
  seats : AllSeats u g.X.book k d E
  done : Finished sc u p (forgetKey (g.X.pre.shift δ).book k) (2*i) (2*i+1) d E
  debit : Debit g.ready d (g.ready.spent q.closed (q.timer l).s δ (2*i) p) E (.expire g.X p)

theorem Secure.inUse (h:Secure g d label pts l xs) : xs≠[] := by
  have room:=emitted_le h.paid.active
  have ac:=h.stock.stock.account
  have dim:=PortBill.dimensions h.stock.space.legal.1 h.stock.space.legal.2
  rw [←PortEpoch.dimension u] at ac dim
  unfold emitted at room
  unfold PortFreshPairs.quota at ac
  intro eq
  rw [eq,List.length_nil] at ac;omega

theorem AwakeToll.releaseSite (q:AwakeToll g y z e δ)
    (h:Secure g d label pts l xs) (wide:128≤header t)
    (hot:y.index 87≠0) (frame:PortDeep.Frame y o g.R u.n) :
    ∃i ys k p E,xs=i::ys ∧ ReleaseSite q l o d i ys k p E := by
  cases xs with
  | nil => exact False.elim (Secure.inUse h rfl)
  | cons i ys =>
    have load:=q.loaded h.toResources
    obtain ⟨ht,hd,ut,ud⟩:=load.stock.unused i List.mem_cons_self
    have names:(q.timer l).s.FreePair (2*i) (2*i+1) :=
      ⟨ht,hd,by omega,ut,ud⟩
    obtain ⟨k,p,rule,one,address,word⟩:=q.disclose hot names
    obtain ⟨E,tickets,whole,slots,pay,bid⟩:=q.metered h.paid hot names rule
    have board:=frame.ready (q.hit.device.outcome q.reloaded.ready).1 wide
    have pos:=g.file.bank.space.nonzero
    have top:=g.file.bank.space.upper
    have low:128≤g.R:=(g.file.plan.geo wide).2.2.2
    have stored:=load.stored.keep (y:=o) (fun j lo _=>frame.ix j (by
      have :=PortFreshBank.before t u;omega))
    have cache:=q.cache h.toOwned
    refine ⟨i,ys,k,p,E,rfl,hot,(frame.ix 87 (by decide)).trans one,
      ⟨board.plan.space,stored,load.stock⟩,names,rule,board,?_,?_,?_,tickets,
      Chronicle.tileLimit rule q.hit.event rfl,whole,slots,pay,bid⟩
    · apply cache.keep (by omega) g.file.bank.link
      intro j high
      have f:=Selection.fencePin g.strips.pos high
      exact frame.ix _ (by omega)
    · exact (frame.ix _ (by unfold zeroCell;omega)).trans address
    · exact (frame.ix _ (by unfold priceAt PortGauge.Trim.Yard.Files.slots;omega)).trans word

#print axioms Secure.inUse
#print axioms AwakeToll.releaseSite
end PortEpoch.Later

