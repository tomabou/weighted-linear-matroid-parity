import PortLibraryRead
import PortWordRun
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! A signed unary shear or receiver wake preserves every dormant
descendant volume. Clock motion can only toggle whole owner masks
on each saved list, even when the old stalk lies inside a new ancestor. -/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityBare ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
open ForestLine (Touch)
open Sweeper (Weather Witness Clear Pass Repair)
set_option maxHeartbeats 1600000
set_option maxRecDepth 6800
variable {F P : Type} {u : Input F P} {a : Desk F P} {s z : Frontline F P}
  {mark : Nat → Option Nat} {w : Books P} {i j x y k : Nat} {d : Diary}
  {L H : List Nat} {r t b : Nat} {c : Cutout} {xs : Nat→List Nat}
open ParityBR ParityBRUnique ParitySenderCuts
open SinglePortStart PortController ParityDefect
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] {sc : Scalars P}
  [LT P] [Std.LawfulOrderLT P] {δ : Lex P}

variable {routes : Nat→List Nat} {storage : Nat→Nat→List Nat}
set_option linter.unusedSectionVars false


namespace Library
variable (p : Library u s w routes storage) (h : Station sc u s w)
include p

omit [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem same (names : z.desk.s.g.block=s.desk.s.g.block)
    (flags : z.mark=s.mark) (axes : z.desk.shelf.axes=s.desk.shelf.axes)
    (keep : ∀ i,InPlay z.desk i→InPlay s.desk i)
    (invariant : ∀ k∈w.cs,∀ i j,w.sets k i=true → w.sets k j=true →
      sep w.sets w.q w.cs i j=w.p i+w.p j →
      z.desk.shelf.M i j=s.desk.shelf.M i j) :
    Library u z w routes storage := by
  constructor
  case member =>
    intro i b m mb ne k mk e
    rw [flags,names] at mb
    exact p.member i b (keep _ m) mb ne k mk e
  intro k mk i mi
  obtain ⟨q,full,incl⟩ := p.stored k mk i mi
  refine ⟨⟨q.here,q.nd,by rw [axes];exact q.axis,by rw [names];exact q.group,
    q.real,q.saved,?_⟩,full,incl⟩
  apply Transfer.fixed (G:=w.wires s.desk) (H:=w.wires z.desk) _ (fun _ h=>.inr ⟨_,h,fun _ _=>Iff.rfl⟩)
    (fun _ h=>.inr ⟨_,h,fun _ _=>Iff.rfl⟩) q.only
  intro j mj l ml _
  have a := incl j mj.1
  have b := incl l ml.1
  have fixed (tie : sep w.sets w.q w.cs j l=w.p j+w.p l) :
      Touch z.desk.shelf.M j l ↔ Touch s.desk.shelf.M j l := by
    have rev : sep w.sets w.q w.cs l j=w.p l+w.p j := by
      rw [ParityTight.sep_symm,AddCommMonoid.add_comm];exact tie
    rw [Touch,Touch,invariant k mk _ _ a b tie,invariant k mk _ _ b a rev]
  exact ⟨fun e=>⟨(fixed e.2).mpr e.1,e.2⟩,fun e=>⟨(fixed e.2).mp e.1,e.2⟩⟩

include h
omit [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem awake (m : j∈s.desk.shelf.axes) (idle : s.desk.s.g.role j=.idle) (i : Nat) :
    Library u (s.rising i j) w routes storage := by
  apply p.same (z:=s.rising i j) rfl rfl rfl _ (fun _ _ _ _ _ _ _=>rfl)
  intro l on
  by_cases eq : s.desk.s.g.block l=s.desk.s.g.block j
  · have active := Desk.Discovery.inside (p:=s.pool j) (x:=i) eq
    have site := active.2.1.mp (on.resolve_right (fun q=>active.2.2 q.2))
    exact .inr ⟨((h.armed.ready.rest _ m idle).1.live l site).1,
      h.armed.quiet _ m idle l site⟩
  have off := Desk.Discovery.off (x:=i) (p:=s.pool j) eq
  exact on.imp (fun ci=>off.2.1.symm.trans ci)
    (fun a=>⟨a.1,off.1.symm.trans a.2⟩)

omit [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem scrub (md : s.mark (s.desk.s.g.block i)=some (s.desk.s.entry i))
    (direct : s.desk.Direct i r) (paid : w.paidAll) :
    Library u ⟨s.desk.scrub i r,s.mark,s.pool⟩ w routes storage := by
  apply p.same (z:=⟨s.desk.scrub i r,s.mark,s.pool⟩) rfl rfl rfl (fun _ a=>a)
  intro k mk l j li ji tie
  exact (h.escrow.marked md).clearedInside h.armed.ready.live direct List.mem_cons_self
    mk (paid k mk) li ji tie

omit [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem swing (md : s.mark (s.desk.s.g.block i)=some i)
    (turn : s.desk.s.Turning sc i r) (paid : w.paidAll) :
    Library u ⟨s.desk.swing i r,s.mark,s.pool⟩ w routes storage := by
  apply p.same (z:=⟨s.desk.swing i r,s.mark,s.pool⟩) rfl rfl rfl
  · intro l a
    exact a.imp (fun q=>q) (fun q=>⟨q.1,(Desk.LiveState.swingIdle q.2).1⟩)
  intro k mk l j li ji tie
  exact (h.escrow.marked md).turnedInside turn List.mem_cons_self mk (paid k mk) li ji tie

omit [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
omit h in
theorem sweep (trail : Sweeper.Pass sc u w s L z) : Library u z w routes storage := by
  obtain ⟨book,mark,_,axis,_⟩ := trail.structural
  refine p.same (by rw [book]) mark axis ?_ (fun _ _ _ _ _ _ tie=>trail.tight tie)
  intro i m
  unfold InPlay at m
  rw [book,axis] at m
  exact m

#print axioms same
#print axioms awake
#print axioms scrub
#print axioms swing
#print axioms sweep
end Library

namespace Volume
variable (q : Volume u s.desk w i b L) (h : Station sc u s w)
  {l : Nat} (ml : l∈w.cs) (sub : ∀j∈L,w.sets l j=true)
include q h ml sub

theorem uniform (m : k∈w.cs)
    (change : (w.tick s.desk s.mark δ).q k≠w.q k) :
    (∀ j∈L,w.sets k j=true) ∨ (∀ j∈L,w.sets k j=false) := by
  obtain ⟨a,mb⟩ := h.ports.cover _ ml
  rw [h.escrow.atKey ml (sub _ q.here)] at mb
  by_cases same : s.desk.s.g.block (w.link k).1=s.desk.s.g.block i
  · obtain ⟨n,_,mask,_,other⟩ := h.ports.owner h.escrow.toNetwork mb δ
    have eq : k=n := Classical.byContradiction (fun ne=>change (other k m ne same))
    subst n
    have off := (h.escrow.marks _ _ mb).2.2 _ ml
    exact .inl (fun j mj=>(mask _ (q.axis mj)).mpr ⟨q.group _ mj,
      fun e=>Bool.false_ne_true (off.symm.trans (e ▸ sub j mj))⟩)
  exact .inr (fun j mj=>Bool.eq_false_iff.mpr
    (fun on=>same ((h.escrow.atKey m on).trans (q.group _ mj))))

theorem pulse (δ : Lex P) :
    Volume u (s.desk.bump δ) (w.tick s.desk s.mark δ) i b L := by
  obtain ⟨a,mb⟩ := h.ports.cover _ ml
  rw [h.escrow.atKey ml (sub _ q.here)] at mb
  refine ⟨q.here,q.nd,q.axis,q.group,q.real,q.saved,?_⟩
  apply Transfer.transfer (f:=id) (fun _=>rfl) (fun _=>Iff.rfl) _ _ _ q.only
  · intro j mj l ml ne
    exact h.ports.tickEdge h.escrow.toNetwork
      ((congrArg s.mark (q.group _ mj.1)).trans mb) (q.axis mj.1) (q.axis ml.1)
      ((q.group _ mj.1).trans (q.group _ ml.1).symm) ne
  · rintro _ ⟨k,m,pos,rfl⟩
    by_cases eq : (w.tick s.desk s.mark δ).q k=w.q k
    · exact .inr (.inr ⟨_,⟨k,m,eq ▸ pos,rfl⟩,fun _ _=>Iff.rfl⟩)
    rcases q.uniform h ml sub m eq with all|off
    · exact .inr (.inl (fun _ m=>all _ m.1))
    exact .inl (fun _ _ v _=>False.elim (Bool.false_ne_true ((off _ v.1.1).symm.trans v.2)))
  rintro _ ⟨k,m,pos,rfl⟩
  by_cases eq : (w.tick s.desk s.mark δ).q k=w.q k
  · exact .inr (.inr ⟨_,⟨k,m,eq.symm ▸ pos,rfl⟩,fun _ _=>Iff.rfl⟩)
  rcases q.uniform h ml sub m eq with all|off
  · exact .inr (.inl (fun _ m=>all _ m.1))
  exact .inl (fun _ _ v _=>False.elim (Bool.false_ne_true ((off _ v.1.1).symm.trans v.2)))

end Volume

theorem Library.clock (p : Library u s w routes storage) (h : Station sc u s w) (δ : Lex P) :
    Library u (s.shift δ) (w.tick s.desk s.mark δ) routes storage := by
  refine ⟨?_,p.member⟩
  intro k mk i mi
  obtain ⟨q,full,sub⟩ := p.stored k mk i mi
  exact ⟨q.pulse h mk sub δ,full,sub⟩

#print axioms Volume.uniform
#print axioms Volume.pulse
#print axioms Library.clock
end PortChart.Exit
