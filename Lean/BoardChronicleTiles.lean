import BoardChronicleBids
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
def tileRequest (u:Input F P) (s:Frontline F P) (w:Books P) (routes:Nat→List Nat)
    (storage:Nat→Nat→List Nat) (k:Nat) : Tiles :=
  let L := (signedNotes s.desk s.mark (indexWords s w storage)).I (bud w k)
  let g := s.desk.s.entry (bud w k)
  bookTiles L (tip w k) g (splitKey u w k) (splitPool u w k routes) (doorRead s.desk.shelf L g)

local notation "TQ" => tileRequest u s w routes storage k
local notation "rest" => forgetKey (w.tick s.desk s.mark δ) k
local notation "out" => debit d (label k)
namespace Active
variable (p:Active u s w d label)
include p

theorem tileLabels (old:RoundState.Release a₀ l₀ δ t b k q) (event:RoundState.Trigger a₀ δ)
    (same:l₀.desk=s.desk) :
    ∃Y:List Nat, (TQ).units.length=Y.length ∧ Y.Nodup ∧ ∀y∈Y,Names u w label k y := by
  have h:=a₀.mounted.st
  have mk:=old.mature.1
  have pay:=old.mature.2.1
  have stock:=a₀.mounted.stock
  have words:=(a₀.prior.main.read h.escrow.toNetwork h.ports).words
  have door:=(h.throughSigned mk pay stock.cab words).1
  have next:=h.advance event.closed event.timed event.pos
  obtain ⟨_,_,clean,cal⟩ := h.paidRefresh same stock.cab stock.vault stock.prior
    event.closed event.timed event.pos mk pay old.mature.2.2
  have paid:=h.paidStock next stock
  have car : Station.Carriers h k := by
    intro i mi active ax
    have acts := next.refreshed.carriers (q:=(TQ)) (pool:=splitPool u w k routes) (xs:=[]) (p:=0)
      mk pay a₀.even clean cal paid.cab.top
    rcases acts i mi active ax with flat|⟨j,n⟩
    · exact .inl ⟨flat.small,flat.keys,flat.bare⟩
    exact .inr ⟨j,n.key,n.owned,n.home,n.clear⟩
  apply p.hist.place.charge (base:=0)
  · exact Parts.once door.nd
  intro z mz
  obtain ⟨i,mi,rfl⟩:=List.mem_map.mp mz
  obtain ⟨ml,ff⟩:=List.mem_filter.mp mi
  obtain ⟨axis,on⟩:=door.reach _ ml
  exact ⟨_,h.splitCode mk a₀.even stock.cab.top car axis on (_root_.of_decide_eq_true ff).1,
    Nat.zero_add _⟩

theorem chargeTiles (old:RoundState.Release a₀ l₀ δ t b k q)
    (event:RoundState.Trigger a₀ δ) (same:l₀.desk=s.desk) :
    dust (out)+(TQ).units.length≤dust d := by
  have st:=a₀.mounted.st
  have top:=highest st old.mature
  have notNew:label k∉d.out.flatMap Outside.create:=fun m=>
    (p.sealed _ old.mature.1 m).notMature old.mature
  have prior:=p.hist.discharge a₀.even st.escrow.unique p.ready top notNew
  obtain ⟨Y,eq,nd,slots⟩:=p.tileLabels old event same
  have bill:=credit p.hist.place p.hist.valid.final old.mature.1 nd slots
  have room:=prior.paid
  unfold dust
  change (below (FamilyDrop d.last (label k))).length -
      ((out).out.flatMap Outside.sons).length+_ ≤ _
  rw [transfer Outside.sons rfl] at room ⊢
  change (d.out.flatMap Outside.sons).length ≤ (below (FamilyDrop d.last (label k))).length at room
  omega

theorem expiredTiles (old:RoundState.Release a₀ l₀ δ t b k q)
    (event:RoundState.Trigger a₀ δ) (same:l₀.desk=s.desk)
    (names:q.result.spent=true→l₀.FreePair t b) :
    ∃ d' label', Active u q.result.front q.result.book d' label' ∧
      dust d'+q.result.kids.length≤dust d ∧ removals d'=removals d+1 ∧
      issuances d'=issuances d+q.result.spent.toNat ∧ d'.out.length=d.out.length+1 ∧
      dust d'+(TQ).units.length≤dust d ∧ AllChildren w k d d' ∧ Finished sc u q (rest) t b d d' := by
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
    exact ⟨_,_,result,balance,flow.1,flow.2,by simp [debit,PortLedger.fillDrop],p.chargeTiles old event same,p.chargeAll old,by simpa [Finished,hot] using rewardDrop d (label k)⟩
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
    refine ⟨_,_,result,eq.symm ▸ balance,step.trans flow.1,?_,?_,?_,?_,?_⟩
    · rw [more,flow.2];rfl
    · simp [recaulk,rise]
    · rw [eq]; exact p.chargeTiles old event same
    · intro test ok; have byCharge:=p.chargeAll old test ok;rw [eq];exact byCharge
    unfold Finished
    rw [ite_eq_left hot]
    refine ⟨pre,r,y,xs,app,tree,st,fr,bk,?_⟩
    simpa only [List.length_map,rewardDrop] using add.rewardAdded
end Active
#print axioms Active.chargeTiles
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

theorem Ready.entire (closed:Closed x.line.desk.s.g x.line.desk.shelf.M)
    (same:l.desk=x.pre.line.desk) (names:q.result.spent=true→l.FreePair t d)
    (evt:Trigger (a.before closed).state δ)
    (cap:x.pre.cap=some (δ+δ)) (old:Release (a.before closed).state l δ t d k q) :
    ∃E, dust E+(tileRequest u x.pre.line x.book x.routes x.pages k).units.length≤dust D ∧ AllChildren x.book k D E ∧ Finished sc u q (forgetKey (x.book.tick x.pre.line.desk x.pre.line.mark δ) k) t d D E ∧ Debit a D (a.spent closed l δ t q) E (.expire x q) := by
  obtain ⟨trail,clean,_,_,act,_,_,basis,eq⟩:=a.state.preparation p a.shield closed
  obtain ⟨E,tag,post,level,ret,more,size,entire,all,pay⟩:=act.expiredTiles old evt same names
  refine ⟨E,entire,all,pay,.release closed trail clean same names evt cap old pay,
    ⟨old.state,old.defended⟩,⟨tag,post⟩,old.sameBasis.trans basis,?_,level,ret,
    Nat.le_of_eq more.symm,?_⟩
  · exact Nat.lt_of_lt_of_eq (old.debit evt same names level (by omega)) eq
  · dsimp [Bill.expire];omega

#print axioms Ready.entire
end Rotor
end RoundState
end PortChart.Exit
