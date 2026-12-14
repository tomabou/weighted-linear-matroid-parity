import BoardChronicleCapStamp
import BoardChronicleCapRestore
import PortOwnerArrivalCold
import PortOwnerReleaseAxes
import PortEpochSeatCount
import PortChartRecutHeated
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
open PortChart.Exit.Chronicle (reward Birth FullSeat)
open BoardCalendar (conduit)
open BoardWalk (Legs)
open ForestLine.Executable (Fork)
open PortEpoch.Physical.Door (Stamp)
open PortEpoch.Physical.Recut (Held shrinkHeatRun shrinkHeat shrinkFee)
variable {v₁ z₁:Ctrl F P} {j:Nat} {bill:List Nat} {r:ReleaseSite q l o d i ys k p E}
set_option maxHeartbeats 6000000
set_option maxRecDepth 11000

def Heated (q:AwakeToll g y z e δ) (l:Log F P) (d E:PortLedger.Record) (i:Nat) (ys:List Nat)
    (k:Nat) (p:Pocket F P) (s₁:Store F) (j:Nat) (bill:List Nat)
    (ask:Nat→Bool) (ticks:List Ticket) (m:Ctrl F P) : Prop :=
  ∃(fr:Log F P) (ms:Nat→Option Nat) (pool:Nat→ForestLine.Executable.Roster)
    (path:Legs) (src dst:Nat) (a:Desk F P) (ds:Nat→Option Nat),
    let Y:=Frontline.mk fr.desk ms pool
    let B:=forgetKey (g.X.pre.shift δ).book k
    let c:=conduit src path
    ∃app:Turnstile sc u Y B,
      Fork app.corner.family src dst c ∧
      ParityGuard.Outside Y.desk.s.g src dst ∧
      PortChart.Exit.Mirror Y B g.X.routes ∧
      (∃saved,Library u Y B g.X.routes saved) ∧
      (p.result.spent=true→Y.desk.shelf.Fresh (Y.desk.tag c (2*i) (2*i+1))) ∧
      p=Pocket.put fr ms pool B p.result.kids path src dst (2*i) (2*i+1) g.X.routes ∧
      (p.result.spent=true→reward d+1+2*(c.keys Y.desk.s.g.block).length+2≤reward E) ∧
      Stamp u Y (q.debitBook l k ask j ticks bill (dropped g k) src dst) s₁ (i::ys) ∧
      Held t u g.R src dst (i::ys) (dropped g k) s₁ m B g.num g.past g.X.routes Y a ds ∧
      Flags t u g.bid Y m

def warm (t:Table) := settleCuts t ;;ₚ shrinkHeat t

theorem ReleaseSite.limit (r:ReleaseSite q l o d i ys k p E) :
    ∀i∈g.X.pre.line.desk.shelf.axes,i<physical u.n := by
  intro j mj
  apply r.file.plan.bound
  change j∈q.reloaded.d.shelf.axes
  rw [q.reloaded.view.shelf]
  exact mj

theorem Restored.heat (h:Restored r v₁ z₁ s₁ j bill) (prior:Band g d label pts l (i::ys))
    (wide:128≤header t) (ask:Nat→Bool) (ticks:List Ticket) :
    bill.Nodup ∧ (∀j∈bill,FullSeat u g.X.book k j) ∧
    (tileRequest u g.X.pre.line g.X.book g.X.routes g.X.pages k).units.length≤bill.length ∧
    ∃m,Runs sc u (warm t) z₁ m (settleCutsFee u.n+shrinkFee t u.n) ∧
      Heated q l d E i ys k p s₁ j bill ask ticks m := by
  obtain ⟨fr,ms,pool,path,src,dst,actual,app,tree,apart,B,N,Df,Ef,mat,_,kept,fresh,mir,lib,
    z₀,S,γ,raw,ds,arr⟩:=h.painted
  let Y:=Frontline.mk fr.desk ms pool
  have st:=q.reloaded.ready.state.mounted.st
  have mk:=r.release.mature.1
  have axes:=Turnstile.releasedAxes st app B N
  have bound:=r.limit
  have even:=q.reloaded.ready.state.even
  refine ⟨arr.once,?_,?_,?_⟩
  · intro m mm
    obtain ⟨ev,n,inn,⟨j,c,eq⟩|⟨lo,hi⟩⟩:=arr.actual m mm
    · exact ⟨ev,n,inn,.inl ⟨j,⟨c.key,c.ne,c.below,c.direct⟩,eq⟩⟩
    exact ⟨ev,n,inn,.inr ⟨lo,fun j cj=>hi j ⟨cj.key,cj.ne,cj.below,cj.direct⟩⟩⟩
  · obtain ⟨Y₀,eq,nd,labels⟩:=(prior.paid.active.sweep q.scan.path).tileLabels r.release q.hit.event rfl
    obtain ⟨post,_,_⟩:=h.parcel.turned arr.moved h.ready h.en
    rw [arr.cost]
    refine Nat.le_trans (Nat.le_of_eq eq) ?_
    exact PortOwnerView.seatCount st mk prior.pairing even bound
      (post.floor.rebook rfl rfl rfl) Y₀ nd labels
  have stamp:Stamp u Y (q.debitBook l k ask j ticks bill (dropped g k) src dst) s₁ (i::ys):=
    r.stamp prior.toSecure app B N Df Ef mat kept h.trail
      (g.X.book.cs.reverse.filter ask) ticks bill (dropped g k) src dst
  obtain ⟨b,prep,good,cold,empty,slot,trim⟩:=arr.trimReadyPacked sc mk r.release.zero app axes
    h.loc h.deep h.signed wide prior.area h.band.available h.band.empty h.band.slot
  have lo:=g.file.bank.space.nonzero
  have hi:=arr.plan.arena.above
  have low:=PortFreshBank.before t u
  have old:PortStrips.Board t u g.R g.X.pre.line.desk b:= by
    apply h.band.strips.copy
    intro j h₁ h₂
    unfold PortStrips.base at h₁
    unfold PortStrips.output at h₂
    exact arr.band trim _ (by omega) (by unfold mark;omega)
  have back : Flags t u g.bid g.X.pre.line b:=carryArchive h.band.flags
    (fun _ hj hi _=>arr.low trim _ (.inr hj) hi)
  have flags:Flags t u g.bid Y b:=by
    unfold Flags at back ⊢
    rw [show Y.desk.shelf.B=g.X.pre.line.desk.shelf.B from B]
    exact back
  have begin₀:vault u.n g.R≤S:=by have :=arr.site;omega
  have buds:∀j∈(forgetKey (g.X.pre.shift δ).book k).cs,bud (forgetKey (g.X.pre.shift δ).book k) j<physical u.n:=
    fun _ mj=>q.reloaded.stalkSmall _ (List.mem_of_mem_erase mj)
  have nodup:g.X.book.cs.Nodup:=st.escrow.unique
  obtain ⟨m,heat,data,paid⟩:=shrinkHeatRun sc good app tree stamp.real.1 buds cold empty slot old wide
    prior.pairing mk nodup st.armed.ready.live.sparse bound st.escrow.layout.1 st.escrow.layout.2
    B N begin₀ prior.area flags
  refine ⟨m,prep.seq heat,fr,ms,pool,path,src,dst,raw,ds,app,tree,apart,mir,lib,fresh,
    actual,?_,stamp,data,paid⟩
  intro hot
  have born:=Birth.hot app app.stock.cab even tree Log.closedStem (fresh hot)
  apply r.hotCost prior.toSecure hot born
  have now:=congrArg Pocket.result actual
  rw [now] at hot ⊢
  simp only [Pocket.put,Settlement.spentDone] at hot
  simp only [Pocket.put,Settlement.done,hot,ite_true]

#print axioms Restored.heat
end PortEpoch.Later

