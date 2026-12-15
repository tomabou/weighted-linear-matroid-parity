import BoardPageIssued
import PortLibraryRun
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityBud ParityConnectGate ParityPeelPass
  ForestLine.Executable
open ForestLine (Touch)
open Reopen Reopen.Gauge Reopen.Gauge.Heritage Reopen.Gauge.Mixed
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7100
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w : Books P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {h : Harvest F P}
  {k l i j x y : Nat} {L : List Nat}

open PortPivot ParityLayout ParityBridge
open Slice (HasPage RealPages RealPaths ChildPaths)
open ParityGuard ParitySenderTrack
open SinglePortStart PortController
open Reopen.Gauge.Stack (extend)
variable {r b t : Nat} {c : Cutout} {z : Frontline F P}
open Sweeper (Pass)
open ParitySenderCuts
variable {δ : Lex P}
namespace Archive
variable (a : Archive u s w routes storage) (base : Station sc u s w)


theorem empty (none : w.cs=[]) : Archive u s w routes storage :=
  ⟨Library.empty none,fun _ m=>False.elim (by rw [none] at m;contradiction)⟩

include a
theorem covered (axes : z.desk.shelf.axes=s.desk.shelf.axes)
    (invariant : ∀ k∈w.cs,∀ i j,w.sets k i=true → w.sets k j=true →
      sep w.sets w.q w.cs i j=w.p i+w.p j →
      z.desk.shelf.M i j=s.desk.shelf.M i j) :
    RealBank u z w := by
  intro k mk i real on
  obtain ⟨L,mi,p,occ,only⟩ := a.real _ mk _ real on
  refine ⟨L,mi,⟨p.nd,by rw [axes];exact p.axis,p.inner,p.real,p.saved⟩,occ,?_⟩
  apply Transfer.fixed (G:=w.wires s.desk) (H:=w.wires z.desk) _
    (fun _ h=>.inr ⟨_,h,fun _ _=>Iff.rfl⟩)
    (fun _ h=>.inr ⟨_,h,fun _ _=>Iff.rfl⟩) only
  intro j mj l ml _
  have jj := p.inner j mj.1
  have ll := p.inner l ml.1
  have fixed (tie : sep w.sets w.q w.cs j l=w.p j+w.p l) :
      Touch z.desk.shelf.M j l ↔ Touch s.desk.shelf.M j l := by
    have rev : sep w.sets w.q w.cs l j=w.p l+w.p j := by
      rw [ParityTight.sep_symm,AddCommMonoid.add_comm];exact tie
    rw [Touch,Touch,invariant k mk _ _ jj ll tie,invariant k mk _ _ ll jj rev]
  exact ⟨fun e=>⟨(fixed e.2).mpr e.1,e.2⟩,fun e=>⟨(fixed e.2).mp e.1,e.2⟩⟩

theorem sweep (trail : Sweeper.Pass sc u w s L z) : Archive u z w routes storage :=
  ⟨a.main.sweep trail,a.covered trail.structural.2.2.2.1 (fun _ _ _ _ _ _ tie=>trail.tight tie)⟩

theorem elsewhere (desk : Desk F P) (c : Cutout) :
    Archive u s w (extend desk w c routes) storage :=
  ⟨a.main.elsewhere desk c,a.real⟩

include base
theorem awake (m : j∈s.desk.shelf.axes) (idle : s.desk.s.g.role j=.idle) (i : Nat) :
    Archive u (s.rising i j) w routes storage :=
  ⟨a.main.awake base m idle i,a.covered rfl (fun _ _ _ _ _ _ _=>rfl)⟩

theorem scrub (md : s.mark (s.desk.s.g.block i)=some (s.desk.s.entry i))
    (direct : s.desk.Direct i r) (paid : w.paidAll) :
    Archive u ⟨s.desk.scrub i r,s.mark,s.pool⟩ w routes storage := by
  refine ⟨a.main.scrub base md direct paid,a.covered rfl ?_⟩
  intro k mk l j li ji tie
  exact (base.escrow.marked md).clearedInside base.armed.ready.live direct List.mem_cons_self
    mk (paid k mk) li ji tie

theorem swing (md : s.mark (s.desk.s.g.block i)=some i)
    (turn : s.desk.s.Turning sc i r) (paid : w.paidAll) :
    Archive u ⟨s.desk.swing i r,s.mark,s.pool⟩ w routes storage := by
  refine ⟨a.main.swing base md turn paid,a.covered rfl ?_⟩
  intro k mk l j li ji tie
  exact (base.escrow.marked md).turnedInside turn List.mem_cons_self mk (paid k mk) li ji tie

theorem clock (δ : Lex P) :
    Archive u (s.shift δ) (w.tick s.desk s.mark δ) routes storage := by
  refine ⟨a.main.clock base δ,?_⟩
  intro k mk i real on
  obtain ⟨L,mi,p,occ,q⟩ := a.real _ mk _ real on
  have vol := p.volume base mk mi q
  exact Slice.tracked ⟨vol.pulse base mk p.inner δ,occ,p.inner⟩

end Archive

#print axioms Archive.clock
#print axioms Archive.sweep
end PortChart.Exit
