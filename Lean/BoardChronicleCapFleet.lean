import BoardChronicleCapSite
namespace PortChart.Exit.Chronicle
open Lean.Grind ParityCode ParityPrice ParityBud ParityConnectGate ParityPeelPass
  ForestLine.Executable
open Reopen Reopen.Gauge Reopen.Gauge.Heritage
open PortController (grand)
open FiveRoundsLedger (Family below nodes kids)
open PortLedger (Forest Valid Record cuts FamilyDrop)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
variable {F P : Type} [IntModule P] [LE P] {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w v : Books P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {h : Harvest F P}
  {k l i j x y a b g : Nat} {L : List Nat} {f : Family} {d : Record} {label : Nat→Nat}
variable [Field F] [DecidableEq F] [DecidableLE P] [DecidableEq P]
  [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {D r t : Nat} {c : Cutout}
open PortPivot ParityLayout ParitySenderTrack
open ForestLine.Executable (Cutout)
local notation "At" => s.desk.s.g.block
local notation "Gate" => s.desk.s.gate
local notation "Span" => c.keys s.desk.s.g.block
local notation "New" => w.folder s.desk c t b
local notation "K" => Desk.spare w.cs
open PortLedger (Outside Valid Record UniqueIn)
open PortPulse (Calls pause active make)
open FiveScanOuter (Chain)
variable {o : PortLedger.Outside} {prior : Calls} {δ : Lex P} {new : Record}
open Station (forgetKey)
open BoardCalendar (Log)
variable {z : Frontline F P} {l₀:Log F P} {q:Pocket F P} {a₀:RoundState sc u s w routes storage}
open BoardCalendar (Sample Adjust)
open BoardWalk
open Station (doorRead splitKey splitPool)
local notation "TQ" => tileRequest u s w routes storage k
local notation "rest" => forgetKey (w.tick s.desk s.mark δ) k
local notation "out" => debit d (label k)
namespace Active
variable (p:Active u s w d label)
include p

theorem exactSlotsPaid (old:RoundState.Release a₀ l₀ δ t b k q)
    (event:RoundState.Trigger a₀ δ) (same:l₀.desk=s.desk)
    (names:q.result.spent=true→l₀.FreePair t b) :
    ∃ d' label', d'.start=d.start ∧ Active u q.result.front q.result.book d' label' ∧
      dust d'+q.result.kids.length≤dust d ∧ removals d'=removals d+1 ∧
      issuances d'=issuances d+q.result.spent.toNat ∧ d'.out.length=d.out.length+1 ∧
      dust d'+(TQ).units.length≤dust d ∧ AllChildren w k d d' ∧ AllSeats u w k d d' ∧ Finished sc u q (rest) t b d d' := by
  obtain ⟨previous,balance⟩:=p.pre old event same
  have paid : invoice (out) := p.ready.debitReady
  have flow:=charges (d:=d) (x:=label k)
  cases hot:q.result.spent with
  | false =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,cold,_⟩:=old.split.detail
    have book: q.result.book=(rest):=(cold hot).2.1
    have result : Active u q.result.front q.result.book (out) label:=by
      refine ⟨book.symm ▸ previous,?_,paid⟩
      intro i mi prior
      exact p.oldSeals old event same names (book ▸ mi) prior
    exact ⟨(out),label,rfl,result,balance,flow.1,flow.2,by simp [debit,PortLedger.fillDrop],p.chargeTiles old event same,p.chargeAll old,p.chargeSeats old,by simpa [Finished,hot] using rewardDrop d (label k)⟩
  | true =>
    obtain ⟨pre,r,y,xs,app,tree,st,fr,bk,single⟩:=old.bareLatch event same names
      p.hist.place p.hist.valid.final hot
    have entered:= (Birth.hot app app.stock.cab a₀.even tree st fr).enter previous.place single
    rw [←bk] at entered
    let X:=assign (grand u) (out)
    have add:=Added.combined (k:=label k) (x:=X) p.ready entered.live
    have result:=Chronicle.join previous entered add
      (fun _ m=>p.oldSeals old event same names m) (old.born hot)
    obtain ⟨more,step,eq⟩:=add.quantity
    refine ⟨_,_,?_,result,eq.symm ▸ balance,step.trans flow.1,?_,?_,?_,?_,?_,?_⟩
    · rfl
    · rw [more,flow.2];rfl
    · simp [recaulk,rise]
    · rw [eq]; exact p.chargeTiles old event same
    · intro test ok; have byCharge:=p.chargeAll old test ok;rw [eq];exact byCharge
    · intro L nd ok;rw [eq];exact p.chargeSeats old L nd ok
    unfold Finished
    rw [ite_eq_left hot]
    refine ⟨pre,r,y,xs,app,tree,st,fr,bk,?_⟩
    simpa only [List.length_map,rewardDrop] using add.rewardAdded
end Active
#print axioms Active.exactSlotsPaid
end PortChart.Exit.Chronicle
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable
open ParityDefect (defect)
open ParityBridge (Basis)
open PortPivot (normalized)
open Reopen Reopen.Gauge Reopen.Gauge.Heritage Reopen.Gauge.Mixed
open PortController (span)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
set_option maxRecDepth 7000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w : Books P}
  {xs routes : Nat→List Nat} {h : Harvest F P} {i j : Nat} {storage : Nat→Nat→List Nat}
variable {z : Frontline F P} {b : Books P} {k t d : Nat} {δ : Lex P}
open ParityGuard (Closed)
open ParityGuard ParityBud ParitySenderTrack BoardCalendar
open Station (forgetKey)
variable {l : Log F P} {q : Pocket F P} {r : Nat} {c : Cutout}

open Sweeper (Pass Clear sweep order)
open Chronicle
open PortController (grand)
variable {L:List Nat} {D E:PortLedger.Record} {label tag:Nat→Nat}

namespace RoundState
namespace Rotor
variable {x y z₁:Sheet F P}
variable (a:Ready sc u x) (p:Active u x.line x.book D label)
include a p

theorem Ready.recordSlots (closed:Closed x.line.desk.s.g x.line.desk.shelf.M)
    (same:l.desk=x.pre.line.desk) (names:q.result.spent=true→l.FreePair t d)
    (evt:Trigger (a.before closed).state δ)
    (cap:x.pre.cap=some (δ+δ)) (old:Release (a.before closed).state l δ t d k q) :
    ∃E, E.start=D.start ∧ issuances E=issuances D+q.result.spent.toNat ∧ dust E+(tileRequest u x.pre.line x.book x.routes x.pages k).units.length≤dust D ∧ AllChildren x.book k D E ∧ AllSeats u x.book k D E ∧ Finished sc u q (forgetKey (x.book.tick x.pre.line.desk x.pre.line.mark δ) k) t d D E ∧ Debit a D (a.spent closed l δ t q) E (.expire x q) := by
  obtain ⟨trail,clean,_,_,act,_,_,basis,eq⟩:=a.state.preparation p a.shield closed
  obtain ⟨E,tag,start,post,level,ret,more,size,entire,all,seats,pay⟩:=act.exactSlotsPaid old evt same names
  refine ⟨E,start,more,entire,all,seats,pay,.release closed trail clean same names evt cap old pay,
    ⟨old.state,old.defended⟩,⟨tag,post⟩,old.sameBasis.trans basis,?_,level,ret,
    Nat.le_of_eq more.symm,?_⟩
  · exact Nat.lt_of_lt_of_eq (old.debit evt same names level (by omega)) eq
  · dsimp [Bill.expire];omega

#print axioms Ready.recordSlots
end Rotor
end RoundState
end PortChart.Exit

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

open PortFreshPairs (demand)

structure Numbered (q:AwakeToll g y z e δ) (l:Log F P) (o:Ctrl F P)
    (d:PortLedger.Record) (i:Nat) (ys:List Nat) (k:Nat) (p:Pocket F P)
    (E:PortLedger.Record) : Prop extends ReleaseSite q l o d i ys k p E where
  start : E.start=d.start
  future : demand E=demand d+p.result.spent.toNat

theorem Numbered.emission (r:Numbered q l o d i ys k p E) :
    emitted E=emitted d+p.result.spent.toNat := by
  rw [emitted,emitted,r.start,r.future,Nat.add_assoc]

theorem AwakeToll.numbered (q:AwakeToll g y z e δ)
    (h:Secure g d label pts l xs) (wide:128≤header t)
    (hot:y.index 87≠0) (frame:PortDeep.Frame y o g.R u.n) :
    ∃i ys k p E,xs=i::ys ∧ Numbered q l o d i ys k p E := by
  cases xs with
  | nil => exact False.elim (Secure.inUse h rfl)
  | cons i ys =>
    have load:=q.loaded h.toResources
    obtain ⟨ht,hd,ut,ud⟩:=load.stock.unused i List.mem_cons_self
    have names:(q.timer l).s.FreePair (2*i) (2*i+1) :=
      ⟨ht,hd,by omega,ut,ud⟩
    obtain ⟨k,p,rule,one,address,word⟩:=q.disclose hot names
    obtain ⟨E,start,paid,tickets,whole,slots,pay,bid⟩:=
      g.ready.recordSlots h.paid.active q.closed rfl (fun _=>names) q.hit.event (q.hit.hot hot).2 rule
    have future:PortFreshPairs.demand E=PortFreshPairs.demand d+p.result.spent.toNat:=by
      obtain ⟨_,new⟩:=bid.next
      simp only [PortFreshPairs.demand,PortLedger.created,PortLedger.Record.localEvents,
        new.hist.external,h.paid.active.hist.external]
      change Chronicle.issuances E+0+0=Chronicle.issuances d+0+0+p.result.spent.toNat
      exact paid
    have board:=frame.ready (q.hit.device.outcome q.reloaded.ready).1 wide
    have pos:=g.file.bank.space.nonzero
    have top:=g.file.bank.space.upper
    have low:128≤g.R:=(g.file.plan.geo wide).2.2.2
    have stored:=load.stored.keep (y:=o) (fun j lo _=>frame.ix j (by
      have :=PortFreshBank.before t u;omega))
    have cache:=q.cache h.toOwned
    refine ⟨i,ys,k,p,E,rfl,⟨hot,(frame.ix 87 (by decide)).trans one,
      ⟨board.plan.space,stored,load.stock⟩,names,rule,board,?_,?_,?_,tickets,
      Chronicle.tileLimit rule q.hit.event rfl,whole,slots,pay,bid⟩,start,future⟩
    · apply cache.keep (by omega) g.file.bank.link
      intro j high
      have f:=Selection.fencePin g.strips.pos high
      exact frame.ix _ (by omega)
    · exact (frame.ix _ (by unfold zeroCell;omega)).trans address
    · exact (frame.ix _ (by unfold priceAt PortGauge.Trim.Yard.Files.slots;omega)).trans word


#print axioms Numbered.emission
#print axioms AwakeToll.numbered
end PortEpoch.Later
