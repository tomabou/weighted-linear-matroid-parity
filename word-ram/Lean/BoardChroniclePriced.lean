import PortChartRoundRotor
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
open Station (forgetKey)
open BoardCalendar (Log)
variable {z : Frontline F P} {l₀:Log F P} {q:Pocket F P} {a₀:RoundState sc u s w routes storage}
variable {δ : Lex P} {new : Record}
def reward (d:Record) := 2*(d.out.flatMap Outside.sons).length + 2*issuances d + removals d

theorem Active.rewardBound (p:Active u s w d label) : reward d ≤ 12*grand u := by
  have a:=Nat.le_trans p.hist.paid (maximum p.hist.valid.final)
  have b:=p.ceiling
  have c:=p.removalCeiling
  unfold reward
  omega

theorem Added.rewardAdded (a:Added d new x L) :
    reward new=reward d+2*L.length+2 := by
  have e:=a.quantity
  unfold reward
  rw [a.branches,List.length_append,e.1,e.2.1]
  omega

theorem rewardDrop (d:Record) (x:Nat) :
    reward (debit d x)=reward d+1 := by
  have e:=charges (d:=d) (x:=x)
  unfold reward
  rw [transfer Outside.sons rfl,e.1,e.2]
  omega
open BoardCalendar BoardWalk
def Priced (s:Frontline F P) (w v:Books P) (d d':Record) : Prop :=
  if v.cs=w.cs then reward d'=reward d else
    ∀i j,s.desk.meet=some (i,j)→reward d'=reward d+2*((s.desk.indexedFork i j).keys s.desk.s.g.block).length+2

def Finished (sc:Scalars P) (u:Input F P) (q:Pocket F P) (v:Books P) (t b:Nat) (d d':Record) :=
  if q.result.spent then
    ∃ (pre : Frontline F P) (r y : Nat) (xs : Legs) (app : Turnstile sc u pre v),
    Fork app.corner.family r y (conduit r xs) ∧
    pre.desk.s.before (conduit r xs)=some r ∧
    pre.desk.shelf.Fresh (pre.desk.tag (conduit r xs) t b) ∧
    q.result.book=v.folder pre.desk (conduit r xs) t b ∧
    reward d'=reward d+1+2*((conduit r xs).keys pre.desk.s.g.block).length+2
  else reward d'=reward d+1

local notation "rest" => forgetKey (w.tick s.desk s.mark δ) k
local notation "out" => debit d (label k)
namespace Active
variable (p:Active u s w d label)
include p
theorem fuseAtPriced (state:RoundState sc u s w routes storage)
    (hit : s.desk.meet=some (i,j)) (same : s.desk.ancestorAt i=s.desk.ancestorAt j)
    (fr : s.desk.shelf.Fresh (s.desk.tag (s.desk.indexedFork i j) t b)) :
    ∃ d' label', Active u (s.fuseAt i j t b) (w.fuse s i j t b) d' label' ∧ dust d'=dust d ∧ removals d'=removals d ∧
      issuances d≤issuances d' ∧ ((w.fuse s i j t b).cs≠w.cs→issuances d'=issuances d+1) ∧
      d'.out.length=d.out.length+(issuances d'-issuances d) ∧
      Priced s w (w.fuse s i j t b) d d' := by
  have h:=state.mounted.st
  have keep : ∀k∈w.cs,label k∈d.out.flatMap Outside.create→
      Sealed (s.fuseAt i j t b) (w.fuse s i j t b) k :=
    fun _ m e=>(p.sealed _ m e).fuseAt h hit same fr
  let c:=s.desk.indexedFork i j
  by_cases pay : s.desk.route s.mark c=.fuse
  · have live:=h.armed.ready.live
    have f:=live.forkRead hit same
    obtain ⟨r,stem⟩:=h.plain.normal live f (live.found hit).2.2
    have add:=liveIssue p.hist.place h state.mounted.stock.cab state.even f stem fr pay
    have book : w.fuse s i j t b=w.folder s.desk c t b:=by
      change w.respond s.desk c t b (s.desk.route s.mark c)=_
      rw [pay];rfl
    rw [←book] at add
    have line:= Added.standalone (x:=assign (grand u) d) p.ready add.live
    have born:= ((Sealed.bornCase h hit same t b).resolve_left (by rw [add.keys];simp)).2
    have result:=Chronicle.join p.hist add line keep born
    obtain ⟨more,ret,eq⟩:=line.quantity
    refine ⟨_,_,result,eq,ret,by omega,fun _=>more,?_,?_⟩
    · rw [more]; simp [append,rise]
    unfold Priced
    rw [ite_eq_right (by rw [add.keys];simp)]
    intro i₀ j₀ meet
    have ids:=Option.some.inj (hit.symm.trans meet)
    cases Prod.mk.inj ids
    subst i₀ j₀
    simpa only [List.length_map] using line.rewardAdded
  have book : w.fuse s i j t b=w:=by
    change w.respond s.desk c t b (s.desk.route s.mark c)=_
    cases resp : s.desk.route s.mark c with
    | fuse => exact False.elim (pay resp)
    | scrub | swing => rfl
  have result:Active u (s.fuseAt i j t b) (w.fuse s i j t b) d label:=
    ⟨book.symm ▸ p.hist,fun _ m=>keep _ (book ▸ m),p.ready⟩
  exact ⟨_,_,result,rfl,rfl,Nat.le_refl _,fun ne=>False.elim (ne (congrArg Books.cs book)),by simp,by simp [Priced,book]⟩

theorem nextPriced (state:RoundState sc u s w routes storage) (e:s.next=some z) :
    ∃ d' label', Active u z (w.next s) d' label' ∧ dust d'=dust d ∧ removals d'=removals d ∧
      issuances d≤issuances d' ∧ ((w.next s).cs≠w.cs→issuances d'=issuances d+1) ∧
      d'.out.length=d.out.length+(issuances d'-issuances d) ∧
      Priced s w (w.next s) d d' := by
  unfold Frontline.next at e
  unfold Books.next
  cases m : s.desk.meet with
  | none =>
    rw [m] at e
    cases q : s.desk.discover with
    | none => simp [q] at e
    | some pair =>
      obtain ⟨i,j⟩ := pair
      simp only [q,Option.some.injEq] at e
      subst z
      exact ⟨_,_,p.wake state.mounted.st q,rfl,rfl,Nat.le_refl _,fun ne=>False.elim (ne rfl),by simp,by simp [Priced]⟩
  | some pair =>
    obtain ⟨i,j⟩ := pair
    rw [m] at e
    by_cases same : s.desk.ancestorAt i=s.desk.ancestorAt j
    · simp only [ite_eq_left same,Option.some.injEq] at e
      subst z
      exact p.fuseAtPriced state m same (s.desk.fresh _)
    simp [same] at e
theorem expiredPriced (old:RoundState.Release a₀ l₀ δ t b k q)
    (event:RoundState.Trigger a₀ δ) (same:l₀.desk=s.desk)
    (names:q.result.spent=true→l₀.FreePair t b) :
    ∃ d' label', Active u q.result.front q.result.book d' label' ∧
      dust d'+q.result.kids.length≤dust d ∧ removals d'=removals d+1 ∧
      issuances d'=issuances d+q.result.spent.toNat ∧ d'.out.length=d.out.length+1 ∧
      Finished sc u q (rest) t b d d' := by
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
    exact ⟨_,_,result,balance,flow.1,flow.2,by simp [debit,PortLedger.fillDrop],by simpa [Finished,hot] using rewardDrop d (label k)⟩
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
    refine ⟨_,_,result,eq.symm ▸ balance,step.trans flow.1,?_,?_,?_⟩
    · rw [more,flow.2];rfl
    · simp [recaulk,rise]
    unfold Finished
    rw [ite_eq_left hot]
    refine ⟨pre,r,y,xs,app,tree,st,fr,bk,?_⟩
    simpa only [List.length_map,rewardDrop] using add.rewardAdded
end Active
#print axioms Active.fuseAtPriced
#print axioms Active.nextPriced
#print axioms Active.expiredPriced
end PortChart.Exit.Chronicle
