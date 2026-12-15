import PortWordStock
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Stock survives wake, both unary shear directions, and a complete
cleanup sweep. In the shear case only tight edges *inside* each
positive old top are compared; raw internal entries need not agree. -/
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


namespace WordStock
variable (p : WordStock u s w xs) (h : Station sc u s w)
include p h

omit [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem same (names : z.desk.s.g.block=s.desk.s.g.block)
    (flags : z.mark=s.mark) (axes : z.desk.shelf.axes=s.desk.shelf.axes)
    (keep : ∀ i,InPlay z.desk i→InPlay s.desk i)
    (invariant : ∀ k∈w.cs,∀ i j,w.sets k i=true → w.sets k j=true →
      sep w.sets w.q w.cs i j=w.p i+w.p j →
      z.desk.shelf.M i j=s.desk.shelf.M i j) :
    WordStock u z w xs := by
  intro i b ci mb ne
  rw [flags,names] at mb
  obtain ⟨q,full⟩ := p i b (keep i ci) mb ne
  obtain ⟨k,mk,_,on⟩ := h.ports.top _ _ mb
  have incl (j : Nat) (mj : j∈xs i) : w.sets k j=true :=
    (on _ (q.axis mj)).mpr ⟨q.group _ mj,fun e=>(List.nodup_cons.mp q.nd).1 (e ▸ mj)⟩
  refine ⟨⟨q.here,q.nd,by rw [axes];exact q.axis,by rw [names];exact q.group,
    q.whole,?_⟩,full⟩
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

omit [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem awake (m : j∈s.desk.shelf.axes) (idle : s.desk.s.g.role j=.idle) (i : Nat) :
    WordStock u (s.rising i j) w xs := by
  apply p.same (z:=s.rising i j) h rfl rfl rfl _ (fun _ _ _ _ _ _ _=>rfl)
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
    WordStock u ⟨s.desk.scrub i r,s.mark,s.pool⟩ w xs := by
  apply p.same (z:=⟨s.desk.scrub i r,s.mark,s.pool⟩) h rfl rfl rfl (fun _ a=>a)
  intro k mk l j li ji tie
  exact (h.escrow.marked md).clearedInside h.armed.ready.live direct List.mem_cons_self
    mk (paid k mk) li ji tie

omit [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem swing (md : s.mark (s.desk.s.g.block i)=some i)
    (turn : s.desk.s.Turning sc i r) (paid : w.paidAll) :
    WordStock u ⟨s.desk.swing i r,s.mark,s.pool⟩ w xs := by
  apply p.same (z:=⟨s.desk.swing i r,s.mark,s.pool⟩) h rfl rfl rfl
  · intro l a
    exact a.imp (fun q=>q) (fun q=>⟨q.1,(Desk.LiveState.swingIdle q.2).1⟩)
  intro k mk l j li ji tie
  exact (h.escrow.marked md).turnedInside turn List.mem_cons_self mk (paid k mk) li ji tie

omit [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem sweep (trail : Sweeper.Pass sc u w s L z) : WordStock u z w xs := by
  obtain ⟨book,mark,_,axis,_⟩ := trail.structural
  refine p.same h (by rw [book]) mark axis ?_ (fun _ _ _ _ _ _ tie=>trail.tight tie)
  intro i m
  unfold InPlay at m
  rw [book,axis] at m
  exact m

#print axioms same
#print axioms awake
#print axioms scrub
#print axioms swing
#print axioms sweep
end WordStock
end PortChart.Exit

