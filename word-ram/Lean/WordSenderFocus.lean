import WordSenderReach
import WordPriceRun
import WordCoupon
import WordOrbit
import PortChartRoundEvent
namespace WordRelative
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ForestLine.Executable BoardCalendar PortPivot BoardWalk PortChart.Exit
open PortChart.Exit.RoundState PortChart.Exit.RoundState.Rotor
open ParityDefect (single)
open RebuildMove (bud tip)
open ForestLine.Executable.Desk (Response)

set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {s z : Frontline F P} {w : Books P}
  {l : Log F P} {δ : Lex P} {xs : Legs}
  {r p t d i j k : Nat} {pool : Nat→Roster} {mark : Nat→Option Nat} {kids : List Nat}
  {routes : Nat→List Nat} {c : Cutout} {memo : Diary}
  {q : Tiles} {b : RebuildLive.State F (Lex P)} {m : k∈b.w.keys}
open Station (splitKey splitPool father dictionary remarks occupied forgetKey)
open BoardCalendar (orient itinerary)

open ParityPriceRead ParityRoute
open PortController (grand)
variable {storage : Nat→Nat→List Nat} {old : RoundState sc u s w routes storage}
  {ls : List Nat} {f g : Nat→Int} {X Y : Lex P}


open PortController SinglePortStart PortChart PortEvent ParityMachine ParityRectRun
open ParityPriceDigits (count)
open Chronicle WordOrbit

open Reopen Reopen.Gauge Reopen.Gauge.Mixed
variable {T : TensorBlocks.Table} {x y : Sheet F P} {D E : PortLedger.Record}
    {go : Rotor.Ready sc u x} {bill : Bill} {n : Nat}
    {c0 : Rotor.Cursor sc u} {inv : List (WordOrbit.Invoice F P)}
namespace Signed


open WordSize ParityPricePlain ParityGrowth
variable (a : RoundInvariant sc u s w routes storage)
variable {W : Nat}



open Heritage
open ParityConnectGate (Below)

/-- The signed offset uses the same public center for all senders. -/
def Beam (sc : Scalars P) (u : Input F P) (B : List Nat) (X : Lex P) :=
  ∃ f, Tagged sc (List.range (grand u)) X f ∧
    ∀ l, -14 ≤ f l + mid B l ∧ f l + mid B l ≤ 14

theorem Tiny.beam {b : Int} (a : Tiny sc u b X) (bound : b≤12) (B : List Nat) :
    Beam sc u B X := by
  obtain ⟨f,h,hf⟩ := a
  exact ⟨f,h,fun l => by have := hf l;have := center B l;omega⟩

theorem mixedBeam (a : RoundInvariant sc u s w routes storage)
    (rest : Rest sc u s w) (x : s.desk.s.Sender) (mj : j∈s.desk.shelf.axes)
    (idle : s.desk.s.g.role j=.idle) (time : s.desk.s.g.h x.val+s.desk.s.g.h j=δ) :
    Beam sc u s.desk.shelf.B (s.desk.s.origin-δ) := by
  obtain ⟨f,h,hf⟩ := idleSmall a rest mj idle
  have offset : Enc sc (s.desk.s.g.h x.val-s.desk.s.origin)
      (ParityRoute.code ((cat a).tree.digit x) (List.range (grand u))) := by
    rw [←a.folios.correspon.labels]
    exact (cat a).tree.encode (cat a).equation x
  have e := negative (joined (joined offset offset) h)
  rw [show -((s.desk.s.g.h x.val-s.desk.s.origin + (s.desk.s.g.h x.val-s.desk.s.origin))
         + (s.desk.s.g.h j+s.desk.s.g.h j)) =
      (s.desk.s.origin-δ)+(s.desk.s.origin-δ) by grind only] at e
  refine ⟨_,e,fun l=>?_⟩
  have c := common a x l
  unfold near at c
  have := hf l
  omega

theorem trigger (rest : Rest sc u s w) (evt : old.Trigger δ) :
    Beam sc u s.desk.shelf.B (s.desk.s.origin-δ) := by
  rcases evt.first.1 with hit|⟨i,j,ok,time,nz⟩
  · obtain ⟨k,_,m,pay,eq⟩ := Books.capRead hit
    obtain ⟨f,t,h⟩ := WordRelative.cap old (δ:=δ) (k:=k) ⟨m,pay,eq⟩
    rw [old.folios.correspon.labels] at t
    exact Tiny.beam (b:=8) ⟨f,t,h⟩ (by decide) _
  have live := old.mounted.st.armed.ready.live
  obtain ⟨mi,mj⟩ := Shelf.places live.sparse (show ForestLine.Touch s.desk.shelf.M i j from .inl nz)
  unfold deadline at time
  dsimp only at time
  split at time
  next both =>
    obtain ⟨t,b⟩ := crossing live.book ⟨i,both.1⟩ ⟨j,both.2⟩ time
    rw [old.folios.correspon.labels] at t
    exact Tiny.beam (b:=4) ⟨_,t,b⟩ (by decide) _
  next no =>
    rcases ok.2.2.resolve_left no with ⟨p,q⟩|⟨p,q⟩
    · exact mixedBeam old.toRoundInvariant rest ⟨i,p⟩ mj q
        (show s.desk.s.g.h i + s.desk.s.g.h j=δ by grind)
    exact mixedBeam old.toRoundInvariant rest ⟨j,q⟩ mi p
      (show s.desk.s.g.h j + s.desk.s.g.h i=δ by grind)

def Focus (sc : Scalars P) (u : Input F P) (x : Sheet F P) :=
  Beam sc u x.line.desk.shelf.B x.line.desk.s.origin

theorem Focus.debit (rest : Rest sc u x.line x.book)
    (pre : Focus sc u x) (tr : Rotor.Debit go D y E bill) : Focus sc u y := by
  unfold Focus
  rw [tr.basis]
  have st := go.state.mounted.st
  cases tr.event with
  | edit step _ =>
    have eq := (WordRelative.edit st step).origin
    simp only [Sheet.next];rw [eq,show x.line.desk.s.origin-0=x.line.desk.s.origin by grind]
    exact pre
  | @join i j t d _ _ _ fr _ =>
    have eq := (WordRelative.responded st fr (x.line.desk.route x.line.mark (x.line.desk.indexedFork i j))).origin
    change Beam _ _ _ ((x.line.desk.route _ _).apply _ _ _ _).s.origin
    rw [eq,show x.line.desk.s.origin-0=x.line.desk.s.origin by grind]
    exact pre
  | rise => exact pre
  | pulse _ trail _ p =>
    have ret := trigger (rest.sweep trail) p.event
    rw [trail.structural.2.2.2.2.1] at ret
    exact ret
  | release _ trail _ same names evt _ gate _ =>
    have ret := trigger (rest.sweep trail) evt
    rw [trail.structural.2.2.2.2.1] at ret
    rw [←(WordRelative.release gate evt same names).origin] at ret
    exact ret

theorem renewFocus (ready : Rotor.Ready sc u x) (r : x.harvest.Restart sc u x.routes) :
    Focus sc u (x.reenter sc u) := by
  have g : x.line.desk.meet=some (x.harvest.v,x.harvest.z) := r.contact.collision
  obtain ⟨⟨_,p₁,p₂⟩,sum,_⟩ := ready.state.mounted.st.armed.ready.live.found g
  have time : x.line.desk.s.g.h x.harvest.v+x.line.desk.s.g.h x.harvest.z=0+0 := by grind
  obtain ⟨t,b⟩ := crossing ready.state.mounted.st.armed.ready.live.book ⟨_,p₁⟩ ⟨_,p₂⟩ time
  rw [ready.state.folios.correspon.labels,show x.line.desk.s.origin-0=x.line.desk.s.origin by grind] at t
  exact Tiny.beam (b:=4) ⟨_,t,b⟩ (by decide) _

open Source
theorem startFocus (big : 4≤u.m) (even : u.m%2=0) (legal : u.Legal)
    (ok : Good T sc u (boot T sc u)) :
    Focus sc u (seed ok).x := by
  obtain ⟨x,h,y,j,tr,room,pc,fresh⟩ := fullStart T PriceBank.program 4 [] sc legal even big PriceBank.uniform
  rw [List.append_nil] at tr
  have e : boot T sc u=y := atEnd tr (stopAt sc u pc) room
  let D := fromResume T h legal even
  have eq : (seed ok).x=initialSheet T sc u (trim D y) := by
    change initialSheet T sc u (clean u (boot T sc u))=_
    rw [e];rfl
  rw [eq]
  have ok' := WordRelative.normalized (PortWeighted.started pc fresh)

  obtain ⟨f,tag,b⟩ := stampTag D
  have h : Tiny sc u 2 (PortLaunch.stamp D) :=
    ⟨f,tag,fun l => by have := b l;split at this <;> omega⟩
  unfold Focus
  change Beam sc u _ (-PortLaunch.signedTime D.u D.sc (trim D y))
  rw [PortLaunch.exactTime ok'.fresh.signed]
  exact h.neg.beam (by decide) _

theorem focus (big : 4≤u.m) (even : u.m%2=0) (legal : u.Legal)
    (p : Reach T sc u x) : Focus sc u x := by
  obtain ⟨D,n,ord⟩ := p
  induction ord with
  | start ok _ => exact startFocus big even legal ok
  | move prev _ tr ih => exact ih.debit (reached big even legal ⟨_,_,prev⟩) tr
  | @renew D E n c0 prev _ _ ih => exact renewFocus prev.valid.1 (cycle c0).1.restart

#print axioms focus
#print axioms trigger

theorem disjoint (a : RoundInvariant sc u s w routes storage)
    (m : i∈s.desk.shelf.axes) (idle : s.desk.s.g.role i=.idle)
    (x : s.desk.s.Sender) (l : Nat) (own : s.desk.s.owner l=s.desk.s.g.block i) :
    (cat a).tree.digit x l=0 := by
  let h := cat a
  refine h.tree.along (fun y => h.tree.digit y l=0) ?_ ?_ x
  · intro y hp
    rw [h.tree.atRoot hp]
    by_cases eq : h.part y l=0
    · exact eq
    have key : s.desk.s.owner l=s.desk.s.g.block y.val := ((cat a).foot y).1.used l eq |>.1
    exact False.elim (a.mounted.st.armed.ready.live.idle _ m idle y.val y.property (key.symm.trans own))
  intro y r hp ih
  by_cases eq : h.tree.owns (h.tree.unit y) l
  · change s.desk.s.owner l=s.desk.s.g.block y.val at eq
    exact False.elim (a.mounted.st.armed.ready.live.idle _ m idle y.val y.property (eq.symm.trans own))
  rw [h.tree.inheritDigit hp eq]
  exact ih

#print axioms disjoint
end Signed
end WordRelative
