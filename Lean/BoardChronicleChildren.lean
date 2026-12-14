import BoardChroniclePriced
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
/-- Every direct normal child, not merely the non-dormant ones. -/
def AllChildren (w:Books P) (k:Nat) (d d':Record) :=
  ∀ test:Nat→Bool,(∀j∈w.cs,test j=true ↔ Child w j k) →
    dust d'+(w.cs.reverse.filter test).length≤dust d

local notation "rest" => forgetKey (w.tick s.desk s.mark δ) k
local notation "out" => debit d (label k)

namespace Active
variable (p:Active u s w d label)
include p

theorem allLabels (nd:w.cs.Nodup) (test:Nat→Bool)
    (ok:∀j∈w.cs,test j=true ↔ Child w j k) :
    let Y:=(w.cs.reverse.filter test).map label
    Y.Nodup ∧ ∀y∈Y,Names u w label k y := by
  have aux:∀ l:List Nat,l⊆w.cs→l.Nodup→(l.map label).Nodup:=by
    intro l
    induction l with
    | nil=>simp
    | cons a l ih=>
      intro sub h
      obtain ⟨abs,tail⟩:=List.nodup_cons.mp h
      have inc:l⊆w.cs:=fun _ m=>sub (List.mem_cons_of_mem _ m)
      rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,ih inc tail⟩
      intro m
      obtain ⟨b,mb,eq⟩:=List.mem_map.mp m
      exact abs (p.hist.place.inj _ (inc mb) _ (sub List.mem_cons_self) eq ▸ mb)
  refine ⟨aux _ (fun _ m=>List.mem_reverse.mp (List.mem_filter.mp m).1)
    (((List.reverse_perm w.cs).symm.nodup nd).filter _),?_⟩
  intro y my
  obtain ⟨b,mb,e⟩:=List.mem_map.mp my
  exact .inr ⟨_,(ok _ (List.mem_reverse.mp (List.mem_filter.mp mb).1)).mp
    (List.mem_filter.mp mb).2,e⟩

theorem chargeAll (old:RoundState.Release a₀ l₀ δ t b k q) :
    AllChildren w k d (out) := by
  have st:=a₀.mounted.st
  have top:=highest st old.mature
  have notNew:label k∉d.out.flatMap Outside.create:=fun m=>
    (p.sealed _ old.mature.1 m).notMature old.mature
  have prior:=p.hist.discharge a₀.even st.escrow.unique p.ready top notNew
  intro test ok
  obtain ⟨nd,slots⟩:=p.allLabels st.escrow.unique test ok
  have bill:=credit p.hist.place p.hist.valid.final old.mature.1 nd slots
  rw [List.length_map] at bill
  have room:=prior.paid
  unfold dust
  change (below (FamilyDrop d.last (label k))).length -
      ((out).out.flatMap Outside.sons).length+_ ≤ _
  rw [transfer Outside.sons rfl] at room ⊢
  change (d.out.flatMap Outside.sons).length ≤ (below (FamilyDrop d.last (label k))).length at room
  omega

theorem expiredFully (old:RoundState.Release a₀ l₀ δ t b k q)
    (event:RoundState.Trigger a₀ δ) (same:l₀.desk=s.desk)
    (names:q.result.spent=true→l₀.FreePair t b) :
    ∃ d' label', Active u q.result.front q.result.book d' label' ∧
      dust d'+q.result.kids.length≤dust d ∧ removals d'=removals d+1 ∧
      issuances d'=issuances d+q.result.spent.toNat ∧ d'.out.length=d.out.length+1 ∧
      AllChildren w k d d' ∧ Finished sc u q (rest) t b d d' := by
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
    exact ⟨_,_,result,balance,flow.1,flow.2,by simp [debit,PortLedger.fillDrop],p.chargeAll old,by simpa [Finished,hot] using rewardDrop d (label k)⟩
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
    refine ⟨_,_,result,eq.symm ▸ balance,step.trans flow.1,?_,?_,?_,?_⟩
    · rw [more,flow.2];rfl
    · simp [recaulk,rise]
    · intro test ok; have byCharge:=p.chargeAll old test ok;rw [eq];exact byCharge
    unfold Finished
    rw [ite_eq_left hot]
    refine ⟨pre,r,y,xs,app,tree,st,fr,bk,?_⟩
    simpa only [List.length_map,rewardDrop] using add.rewardAdded
end Active
#print axioms Active.chargeAll
#print axioms Active.expiredFully
end PortChart.Exit.Chronicle
