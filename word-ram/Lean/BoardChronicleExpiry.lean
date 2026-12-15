import BoardChroniclePosted
import PortChartRoundRecharged
import PortChartRoundCharge
import PortChartRoundPlanned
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

theorem highest (h:Station sc u s w) (m:Mature s w δ k) : Top w k := by
  refine ⟨m.1,?_⟩
  intro j mj sub
  apply Classical.byContradiction;intro ne
  have hit:=sub _ (h.escrow.toNetwork.tipData m.1).2
  have off:=h.atTip m.1 m.2.1 (h.escrow.unique.mem_erase_iff.mpr ⟨ne,mj⟩)
  exact Bool.false_ne_true (off.symm.trans hit)

local notation "rest" => forgetKey (w.tick s.desk s.mark δ) k
local notation "out" => debit d (label k)

namespace Active
variable (p:Active u s w d label)
include p
theorem pre (old:RoundState.Release a₀ l₀ δ t b k q)
    (event:RoundState.Trigger a₀ δ) (same:l₀.desk=s.desk) :
    Lineage u (rest) (out) label ∧ dust (out)+q.result.kids.length ≤ dust d := by
  have st:=a₀.mounted.st
  have top:=highest st old.mature
  have notNew:label k∉d.out.flatMap Outside.create:=fun m=>
    (p.sealed _ old.mature.1 m).notMature old.mature
  have prior:=p.hist.discharge a₀.even st.escrow.unique p.ready top notNew
  refine ⟨prior.keep rfl (fun _ _=>rfl),?_⟩
  obtain ⟨Y,len,nd,slots⟩:=old.kids event same p.hist.place
  have a:=credit p.hist.place p.hist.valid.final old.mature.1 nd slots
  have b:=prior.paid
  unfold dust
  change (below (FamilyDrop d.last (label k))).length -
      ((out).out.flatMap Outside.sons).length+q.result.kids.length ≤ _
  rw [transfer Outside.sons rfl] at b ⊢
  change (d.out.flatMap Outside.sons).length ≤ (below (FamilyDrop d.last (label k))).length at b
  omega

theorem oldSeals (old:RoundState.Release a₀ l₀ δ t b k q)
    (event:RoundState.Trigger a₀ δ) (same:l₀.desk=s.desk)
    (names:q.result.spent=true→l₀.FreePair t b)
    (mi:i∈(rest).cs) (prior:label i∈(out).out.flatMap Outside.create) :
    Sealed q.result.front q.result.book i := by
  rw [transfer Outside.create rfl] at prior
  exact (p.sealed _ (List.mem_of_mem_erase mi) prior).release old event same names

theorem expired (old:RoundState.Release a₀ l₀ δ t b k q)
    (event:RoundState.Trigger a₀ δ) (same:l₀.desk=s.desk)
    (names:q.result.spent=true→l₀.FreePair t b) :
    ∃ d' label', Active u q.result.front q.result.book d' label' ∧
      dust d'+q.result.kids.length≤dust d ∧ removals d'=removals d+1 ∧
      issuances d'=issuances d+q.result.spent.toNat ∧ d'.out.length=d.out.length+1 := by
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
    exact ⟨_,_,result,balance,flow.1,flow.2,by simp [debit,PortLedger.fillDrop]⟩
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
    refine ⟨_,_,result,eq.symm ▸ balance,step.trans flow.1,?_,?_⟩
    · rw [more,flow.2];rfl
    simp [recaulk,rise]
end Active

#print axioms Active.expired
end PortChart.Exit.Chronicle
