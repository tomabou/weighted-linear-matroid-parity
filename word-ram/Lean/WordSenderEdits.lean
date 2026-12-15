import WordSenderRest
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

variable (v : Rest sc u s w) (h : Station sc u s w)

include v
theorem Rest.shake (pick : ∀ i,s.desk.s.g.block i=z.desk.s.g.block i)
    (name : s.mark=z.mark)
    (sleep : ∀i,z.desk.s.g.role i=.idle → s.desk.s.g.role i=.idle)
    (watch : ∀ k d,z.mark k=some d → z.desk.s.g.role d=.minus → z.desk.s.candidate d=true) :
    Rest sc u z w := by
  refine ⟨fun i mi m r=>v.real i mi ?_ (sleep i r),fun k mk m r=>v.face k mk ?_ (sleep _ r),watch⟩
  · rw [pick,name];exact m
  rw [pick,name];exact m

theorem Rest.scrub (i r : Nat) : Rest sc u (Sweeper.erase s i r) w :=
  v.shake (fun _ => rfl) rfl (fun _ m=>m) v.watch

theorem Rest.sweep (trail : Sweeper.Pass sc u w s ls z) : Rest sc u z w := by
  induction trail with
  | stop => exact v
  | more q _ ih =>
    cases q with
    | skip => exact ih v
    | edit => exact ih (v.scrub _ _)

include h
theorem Rest.swing (label : s.mark (s.desk.s.g.block i)=some i) (p : s.desk.s.Turning sc i r) :
    Rest sc u ⟨s.desk.swing i r,s.mark,s.pool⟩ w := by
  refine v.shake (fun _ => rfl) rfl ?_ ?_
  · intro j m
    change (s.desk.s.reorient i).g.role j=.idle at m
    unfold Book.reorient at m
    dsimp only at m
    split at m
    · split at m <;> contradiction
    exact m
  intro k d tag act
  change s.mark k=some d at tag
  change s.desk.s.candidate d=true
  by_cases eq : s.desk.s.g.block d=s.desk.s.g.block i
  · have id : d=i := Option.some.inj (tag.symm.trans
      ((congrArg s.mark ((h.escrow.marks _ _ tag).2.1.symm.trans eq)).trans label))
    subst d
    exact p.book.candidate p.sends
  exact v.watch k d tag ((Book.Turning.outside eq).symm.trans act)

theorem Rest.wake (hit : s.desk.discover=some (i,j)) : Rest sc u (s.rising i j) w := by
  refine v.shake (fun _ => rfl) rfl ?_ ?_
  · intro l m
    change (s.desk.s.wake (s.pool j) i j).g.role l=.idle at m
    simp only [Book.wake] at m
    split at m
    · split at m <;> contradiction
    exact m
  intro k d tag act
  change s.mark k=some d at tag
  change (s.desk.s.wake (s.pool j) i j).g.role d=.minus at act
  change (s.desk.s.wake (s.pool j) i j).candidate d=true
  by_cases eq : s.desk.s.g.block d=s.desk.s.g.block j
  · have key := (h.escrow.marks _ _ tag).2.1.symm.trans eq
    obtain ⟨_,_,idle,_,edge⟩ := h.armed.ready.live.discovered hit
    have old := (Shelf.places h.armed.ready.live.sparse edge).2
    obtain ⟨_,_,acts⟩ := h.armed.ready.rest j old idle
    rw [←key,tag] at acts
    simp only [Book.wake,ite_eq_left eq,decide_eq_true_eq]
    exact .inl acts.2
  simp only [Book.wake,ite_eq_right eq] at act ⊢
  exact v.watch k d tag act

theorem Rest.shift (δ : Lex P) : Rest sc u (s.shift δ) (w.tick s.desk s.mark δ) := by
  refine ⟨?_,?_,v.watch⟩
  · intro i mi tag r
    change s.mark (s.desk.s.g.block i)=none at tag
    change s.desk.s.g.role i=.idle at r
    have u := v.real i mi tag r
    rw [Books.tick];dsimp only
    rw [PortChart.Exit.velocity,tag];simp only [r,ParityGuard.move]
    simpa only [show w.p i+0=w.p i by grind] using u
  intro k mk tag r
  change s.mark (s.desk.s.g.block (w.stalk k))=some (w.stalk k) at tag
  change s.desk.s.g.role (w.stalk k)=.idle at r
  have u := v.face k mk tag r
  have side : s.desk.s.g.block (w.stalk k)=s.desk.s.g.block (w.link k).1 := by
    unfold Books.stalk;split
    · exact (h.escrow.inner _ mk).symm
    rfl
  rw [side] at tag
  have freeze (j : Nat) (eq : s.desk.s.g.block j=s.desk.s.g.block (w.link k).1) :
      PortChart.Exit.velocity s.desk s.mark δ j=0 := by
    rw [PortChart.Exit.velocity,eq,tag];dsimp only
    split <;> simp [r,ParityGuard.move]
  change Tiny sc _ _ (w.q k + (_+_))
  rw [freeze _ rfl,freeze _ (h.escrow.inner _ mk).symm]
  simpa only [show w.q k+(0+0)=w.q k by grind] using u

theorem Rest.fold
    (fresh : s.desk.shelf.Fresh (s.desk.tag c t d)) (plan : s.desk.s.Plan c t d)
    (stem : s.desk.s.before c=some r) :
    Rest sc u (latch s c t d) (w.folder s.desk c t d) := by
  have pay := Reprice.folder (w:=w) (fun i m=>realAxis h m) fresh
  have old (i : Nat) (ax : i∈s.desk.shelf.axes)
      (off : (s.desk.clip c t d).s.g.role i=.idle) :
      s.desk.s.g.role i=.idle ∧
      (latch s c t d).mark ((s.desk.clip c t d).s.g.block i)=s.mark (s.desk.s.g.block i) := by
    have skip : ¬s.desk.s.activeKey c (s.desk.s.g.block i) := by
      intro on
      simp only [Desk.clip,Book.fold,ite_eq_left on] at off
      split at off
      · contradiction
      split at off <;> contradiction
    have q := Band.untouched (mark:=s.mark) fresh plan ax skip
    rw [q.1]
    exact ⟨q.2.1.symm.trans off,q.2.2.2.2.2⟩
  constructor
  · intro i mi tag z
    obtain ⟨idle,name⟩ := old i (realAxis h mi) z
    have a := v.real _ mi (name.symm.trans tag) idle
    rcases pay.real _ mi with eq|eq
    · rw [eq];exact a
    rw [eq];exact a.neg
  · intro k mk tag z
    rcases pay.face _ mk with eq|⟨m,eq⟩
    · rw [eq];exact Tiny.zero _ _ (by decide)
    have ax : w.stalk k∈s.desk.shelf.axes := by
      unfold Books.stalk
      split <;> first | exact (h.escrow.axes m).1 | exact (h.escrow.axes m).2
    rw [(w.pushOld stem t d m).2.2] at tag z
    obtain ⟨idle,name⟩ := old _ ax z
    rw [eq];exact v.face _ m (name.symm.trans tag) idle
  intro k j tag z
  change Response.fuse.next s.desk c d s.mark k=some j at tag
  by_cases same : k=s.desk.s.tipKey c
  · subst k
    rw [Band.put stem] at tag
    have eq := Option.some.inj tag
    subst j
    simp [latch,Desk.clip,Book.fold,stem]
  have miss : ¬s.desk.s.activeKey c k := by
    intro on
    simp [Response.next,same,on] at tag
  rw [Band.retained plan miss] at tag
  obtain ⟨ax,key,_⟩ := h.escrow.marks _ _ tag
  have q := Band.untouched (mark:=s.mark) fresh plan ax (key.symm ▸ miss)
  exact q.2.2.2.2.1.mpr (v.watch k j tag (q.2.1.symm.trans z))

theorem Rest.fuseAt
    (hit : s.desk.meet=some (i,j)) (same : s.desk.ancestorAt i=s.desk.ancestorAt j)
    (fr : s.desk.shelf.Fresh (s.desk.tag (s.desk.indexedFork i j) t d)) :
    Rest sc u (s.fuseAt i j t d) (w.fuse s i j t d) := by
  let c:=s.desk.indexedFork i j
  have r:=h.armed.ready
  have f:=r.live.forkRead hit same
  have legal:=r.live.routed r.active hit f
  change Rest sc u ⟨(s.desk.route s.mark c).apply s.desk c t d,
    (s.desk.route s.mark c).next s.desk c d s.mark,s.pool⟩
    (w.respond s.desk c t d (s.desk.route s.mark c))
  generalize route : s.desk.route s.mark c=response at *
  cases legal with
  | fuse _ =>
    obtain ⟨i,stem⟩:=h.plain.normal r.live f (r.live.found hit).2.2
    exact v.fold h fr
      (r.live.book.plan (b:=r.live.family) rfl rfl f (r.live.free fr)) stem
  | scrub _ _ => exact v.scrub _ _
  | swing p _ _ => exact v.swing h (Desk.swingRead route) p

theorem Rest.next (e : s.next=some z) : Rest sc u z (w.next s) := by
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
      exact v.wake h q
  | some pair =>
    obtain ⟨i,j⟩ := pair
    rw [m] at e
    by_cases same : s.desk.ancestorAt i=s.desk.ancestorAt j
    · simp only [ite_eq_left same,Option.some.injEq] at e
      subst z
      exact v.fuseAt h m same (s.desk.fresh _)
    simp [same] at e

#print axioms Rest.next
#print axioms Rest.sweep
#print axioms Rest.shift
end Signed
end WordRelative
