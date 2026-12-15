import WordSenderOpening
import WordSenderIdle
import WordSourceWindow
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

theorem Rest.release {q : Pocket F P} (v : Rest sc u s w) (tr : old.Release l δ t d k q)
    (event:old.Trigger δ) (same:l.desk=s.desk)
    (names:q.result.spent=true→l.FreePair t d) : Rest sc u q.result.front q.result.book := by
  have st:=old.mounted.st
  have take:=tr.cash
  simp only [Station.pull,tr.selected,dite_eq_left tr.mature.1,Option.some.injEq] at take
  rw [←take] at names ⊢
  exact st.withPagesRest tr.mature.1 tr.mature.2.1 old.even routes same old.mounted.free old.mounted.stock
    event.closed event.timed event.pos (old.prior.main.read st.escrow.toNetwork st.ports).words
    old.folios old.both tr.mature.2.2 names v (Hidden.shift old.toRoundInvariant δ)

theorem Rest.event (v : Rest sc u x.line x.book) (tr : Rotor.Event go D y E bill) :
    Rest sc u y.line y.book := by
  have st := go.state.mounted.st
  cases tr with
  | edit e _ => exact v.next st e
  | join hit same fr _ => exact v.fuseAt st hit same fr
  | rise _ e => exact v.wake st e
  | pulse cl trail _ _ => exact (v.sweep trail).shift (go.before cl).state.mounted.st _
  | release _ trail _ same names evt _ old _ => exact (v.sweep trail).release old evt same names

theorem Rest.reenter (v : Rest sc u x.line x.book) (ready : Rotor.Ready sc u x)
    (r : x.harvest.Restart sc u x.routes) :
    Rest sc u (x.reenter sc u).line (x.reenter sc u).book := by
  have g : x.line.desk.meet=some (x.harvest.v,x.harvest.z) := r.contact.collision
  obtain ⟨⟨_,p₁,p₂⟩,sum,_⟩ := ready.state.mounted.st.armed.ready.live.found g
  have bank := saveAll ready.state.toRoundInvariant ⟨_,p₁⟩ ⟨_,p₂⟩ sum v
  have now := bank.next (Reprice.augmentation r.contact)
  have h := (Compact.ready r).force
  have old := Compact.Indexed.station r.present.base r.present.even
  let w := reserve x.harvest.board
  constructor
  · intro i mi _ _
    have fixed := (old.fixedReal r.present.even).back mi
    change Tiny sc u 4 (w.p ((Compact.axis (span u) w).get i))
    rw [fixed]
    exact now.real _ mi
  · intro k mk _ _
    exact now.face _ ((Compact.cut w).inverse (L:=w.cs) |>.mp mk)
  intro k d tag minus
  obtain ⟨j,t,_,e⟩ := Reopen.markerAt h tag
  have idle : (x.reenter sc u).line.desk.s.g.role (Reopen.bud (Compact.accounts (span u) (reserve x.harvest.board)) j)=.idle :=
    Reopen.topIdle h t
  rw [e,idle] at minus
  contradiction

#print axioms Rest.event
#print axioms Rest.reenter

variable {J : Job F P}
def band (n l : Nat) (z : Int) : Prop := if l<n then 0≤z ∧ z≤1 else -1≤z ∧ z≤0

theorem gapTag (n : j<count J.u) (m : i<J.u.m) :
    ∃ f, Enc J.sc (PortEvent.gap J.u J.x i j) (ParityRoute.code f (List.range (grand J.u))) ∧
    ∀ l,band (count J.u) l (f l) := by
  have h := pair32 (D:=J) (j:=j) (by unfold grand;omega)
  have k := pair32 (D:=J) (j:=count J.u+i) (by unfold grand;omega)
  unfold PortEvent.gap
  rw [show pairPrice J.x j - pairPrice J.x (count J.u + i) =
    pairPrice J.x j + -pairPrice J.x (count J.u + i) by grind]
  refine ⟨_,joined h (negative k),?_⟩
  intro l
  unfold band PortLaunch.mark
  split <;> split <;> split <;> omega

theorem stampTag (J : Job F P) :
    ∃ f, Tagged J.sc (List.range (grand J.u)) (PortLaunch.stamp J) f ∧
      ∀ l,if l<count J.u then 0≤f l ∧ f l≤2 else -2≤f l ∧ f l≤0 := by
  obtain ⟨_,a,ha⟩ := gapTag J.offer.line J.offer.row
  obtain ⟨_,b,hb⟩ := gapTag J.offer.line J.offer.col
  have e := joined a b
  rw [←clock_eq J.sc] at e
  refine ⟨_,e,?_⟩
  intro l
  have g := ha l;have h := hb l
  unfold band at *
  split <;> split at g <;> split at h <;> omega

theorem shiftTag (m : j<count J.u) :
    Tiny J.sc J.u 2 (PortPivot.shift J.u J.x (PortLaunch.stamp J) j) := by
  unfold PortPivot.shift
  split
  · have ok : PortPivot.gate J.u j < J.u.m := by
      have h := last_spec (Live J.u j) J.u.m
      unfold PortPivot.gate PortPivot.sender
      cases e : PortPivot.last (Live J.u j) J.u.m with
      | none => exact J.legal.1
      | some r => rw [e] at h;exact h.1
    obtain ⟨_,a,ha⟩ := stampTag J
    obtain ⟨_,b,hb⟩ := gapTag m ok
    have h := joined a (negative (joined b b))
    generalize PortEvent.gap J.u J.x (PortPivot.gate J.u j) j=g at *
    rw [show PortLaunch.stamp J+PortLaunch.stamp J+ -(g+g)=
      PortLaunch.stamp J-g+(PortLaunch.stamp J-g) by grind] at h
    refine ⟨_,h,?_⟩
    intro l
    have x:=ha l;have y:=hb l
    unfold band at y
    split at x <;> split at y <;> omega
  exact Tiny.zero _ _ (by decide)

theorem launchTag (m : i<span J.u) :
    Tiny J.sc J.u 4 (PortPivot.resumeH J.u J.sc J.x J.d i) := by
  have g := pair32 (D:=J) (j:=i/2) (by have := totalColumns J.u J.even;omega)
  have z : Tiny J.sc J.u 2 (pairPrice J.x (i/2)) := by
    refine ⟨_,joined g g,?_⟩
    intro l;unfold PortLaunch.mark;split <;> decide
  suffices tag : Tiny J.sc J.u 4 (atPrice J.u J.x (PortLaunch.stamp J) i) by
    unfold resumeH
    split
    · exact tag.neg
    exact tag
  have sub (y : Lex P) (b : Tiny J.sc J.u 2 y) : Tiny J.sc J.u 4 (pairPrice J.x (i/2)-y) := by
    rw [show pairPrice J.x (i/2)-y=pairPrice J.x (i/2)+ -y by grind]
    exact z.add b.neg
  unfold atPrice
  dsimp only
  split
  next live =>
    have u := shiftTag (J:=J) live
    split
    · exact z.add u
    exact sub _ u
  have b : Tiny J.sc J.u 2 (PortLaunch.stamp J) := by
    obtain ⟨_,h,hs⟩ := stampTag J
    exact ⟨_,h,fun l => by have hl:=hs l;split at hl <;> omega⟩
  split
  · exact z.add b
  exact sub _ b

open Source
theorem seeded (big : 4≤u.m) (even : u.m%2=0) (legal : u.Legal)
    (ok : Good T sc u (boot T sc u)) :
    Rest sc u (seed ok).x.line (seed ok).x.book := by
  obtain ⟨x,h,y,j,tr,room,pc,fresh⟩ := fullStart T PriceBank.program 4 [] sc legal even big PriceBank.uniform
  rw [List.append_nil] at tr
  have e : boot T sc u=y := atEnd tr (stopAt sc u pc) room
  let D := fromResume T h legal even
  have eq : (seed ok).x=initialSheet T sc u (trim D y) := by
    change initialSheet T sc u (clean u (boot T sc u))=_
    rw [e];rfl
  rw [eq]
  have ok' := WordRelative.normalized (PortWeighted.started pc fresh)
  refine ⟨?_,fun _ m=>(nomatch m),fun _ _ m=>(nomatch m)⟩
  intro i mi _ _
  rw [PortChart.Exit.graph,PortController.fullLabels u even] at mi
  change Tiny sc u 4 (PortLaunch.read D.u (trim D y) i)
  rw [PortLaunch.readExact ok'.fresh.signed (List.mem_range.mp mi)]
  exact launchTag (J:=D) (List.mem_range.mp mi)

theorem reached (big : 4≤u.m) (even : u.m%2=0) (legal : u.Legal)
    (p : Reach T sc u x) : Rest sc u x.line x.book := by
  obtain ⟨D,n,ord⟩ := p
  induction ord with
  | start ok _ => exact seeded big even legal ok
  | move _ _ tr ih => exact ih.event tr.event
  | @renew D E n c0 prev _ _ ih => exact ih.reenter prev.valid.1 (cycle c0).1.restart

theorem exposed (big : 4≤u.m) (even : u.m%2=0) (legal : u.Legal)
    (p : Reach T sc u x) (m : i∈x.line.desk.shelf.axes) (idle : x.line.desk.s.g.role i=.idle) :
    Tiny sc u 12 (x.line.desk.s.g.h i) :=
  idleSmall p.authorized.1.state.toRoundInvariant (reached big even legal p) m idle

#print axioms seeded
#print axioms reached
#print axioms exposed
end Signed
end WordRelative
