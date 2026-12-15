import ForestIndices

/-!
Proofs for arbitrary repeated contractions and discoveries. The
postconditions are physical array identities; neither termination
nor absence of a new collision is part of those identities.
-/
namespace ForestLine.Executable
open Lean.Grind ParityCode ParityExplore ParityGuard ParityUnits
  ParitySenderTrack ParityFrontier ParityFrontierRound ParityBud ParityCollision
variable {F P Q : Type} [Field F] [IntModule Q] [LE Q] [LT Q]
  {p q : Panel F Q} {u : Input F P} {A : List Nat} {c : Cutout} {x y t b : Nat}

structure Wired (A : List Nat) (p : Panel F Q) : Prop where
  real : LandedBlocks A p
  encoding : ∀ i j, Strong p.g i j → p.g.h i + p.g.h j = 0 →
    p.units.value (p.g.h i) + p.units.value (p.g.h j) = p.atlas.shift
  idle : ∀ y ∈ ParityExplore.axis p, p.g.role y = .idle →
    (∃ a ∈ A, p.g.block a = p.g.block y) ∧
      ∀ z, p.g.role z = .plus → p.g.block z ≠ p.g.block y

structure FoldView (A : List Nat) (p q : Panel F Q) (c : Cutout) (t b : Nat) : Prop where
  fresh : (Shelf.fromPanel p).Fresh (c.atPanel p t b)
  board : Shelf.fromPanel q = (Shelf.fromPanel p).applyClip (c.atPanel p t b)
  regroup : Regroup A p q c
  direct : (c.keys p.g.block).length = 1 → ∀ i, q.g.role i = .plus →
    p.g.role i = .plus ∧ q.g.block i = c.fuse p.g.block i ∧ q.g.h i = p.g.h i

structure GrowView (A : List Nat) (p q : Panel F Q) (y : Nat) : Prop where
  basis : q.B = p.B
  real : ∀ i ∈ A, q.g.block i = p.g.block i
  image : ∀ i, p.g.role i = .plus → ∃ j, q.g.role j = .plus ∧ q.g.block j = p.g.block i
  marked : ∃ j, q.g.role j = .plus ∧ q.g.block j = p.g.block y

theorem GrowView.progress (h : GrowView A p q y) (w : Wired A p) (v : Valid u q)
    (idle : p.g.role y = .idle) (e : p.graph.edge x y) : Grow A p q y := by
  have ay : y ∈ ParityExplore.axis p :=
    ((p.dual.edge _ _).mp e).1.elim (fun z => List.mem_append_right _ z.2.1)
      (fun z => List.mem_append_left _ z.1)
  obtain ⟨⟨a,ma,ea⟩,new⟩ := w.idle y ay idle
  refine ⟨⟨?_,?_⟩,a,ma,ea,?_,?_⟩
  · intro i mi j mj eq
    rw [h.real i mi,h.real j mj,eq]
  · intro i mi m
    simp only [reached,List.any_eq_true,decide_eq_true_eq] at m ⊢
    obtain ⟨z,_,sz,eq⟩ := m
    obtain ⟨j,sj,bj⟩ := h.image z sz
    exact ⟨j,v.live j sj,sj,bj.trans (eq.trans (h.real i mi).symm)⟩
  · apply Bool.eq_false_iff.mpr
    intro m
    obtain ⟨z,_,e⟩ := List.any_eq_true.mp m
    obtain ⟨sz,eq⟩ := _root_.of_decide_eq_true e
    exact new z sz (eq.trans ea)
  · obtain ⟨j,sj,bj⟩ := h.marked
    simp only [reached,List.any_eq_true,decide_eq_true_eq]
    exact ⟨j,v.live j sj,sj,bj.trans (ea.symm.trans (h.real a ma).symm)⟩

theorem FoldView.basis (h : FoldView A p q c t b) : q.B = p.B :=
  (congrArg Shelf.B h.board).trans (Shelf.basis _ _).1

variable [DecidableEq F] [DecidableEq Q] [Std.IsLinearOrder Q]
  [Std.LawfulOrderLT Q] [OrderedAdd Q]

theorem FoldView.cleared (h : FoldView A p q c t b) (w : Wired A p)
    (v : Valid u p) (v' : Valid u q) (hit : meet p = some (x,y))
    (f : Fork p.units x y c) (single : (c.keys p.g.block).length = 1) :
    meet q = none := by
  apply (ParitySenderScan.missed q.atlas q.dual (dis v') v'.live).mpr
  intro i j strong edge
  obtain ⟨nz,eq⟩ := externalEq v' strong.1 edge
  obtain ⟨si,bi,hi⟩ := h.direct single i strong.2.1
  obtain ⟨sj,bj,hj⟩ := h.direct single j strong.2.2
  rw [hi,hj] at eq
  have d : p.g.block i ≠ p.g.block j :=
    fun e => strong.1 (bi.trans ((c.respect e).trans bj.symm))
  obtain ⟨st,old,_⟩ := ParitySenderScan.found p.atlas p.dual (dis v) hit
  have unique := ParitySender.sidon (forest p.units) si sj st.2.1 st.2.2 d st.1
    ((w.encoding i j ⟨d,si,sj⟩ eq).trans (p.atlas.tight x y st old).symm)
  have gone : ¬Touch q.M x y := by
    change ¬Touch (Shelf.fromPanel q).M x y
    rw [h.board]
    exact f.immediate v h.fresh old single
  rcases unique with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact gone nz
  exact gone nz.symm

theorem FoldView.progress (h : FoldView A p q (codedFork p x y) t b) (w : Wired A p)
    (v : Valid u p) (v' : Valid u q) (hit : meet p = some (x,y))
    (same : root p.units x = root p.units y) : Fold A p q := by
  have f := commonFork v hit same
  exact f.fold w.real h.regroup v' (fun e => h.cleared w v v' hit f (f.adjacent.mp e))

theorem dropFold (h : FoldView (ends (lines u)) p q (codedFork p x y) t b)
    (w : Wired (ends (lines u)) p) (v : Valid u p) (v' : Valid u q)
    (hit : meet p = some (x,y)) (same : root p.units x = root p.units y) :
    budget q (ends (lines u)) < budget p (ends (lines u)) :=
  ParityFrontierRound.merge (ParityPad.nd u) hit (h.progress w v v' hit same)

#print axioms GrowView.progress
#print axioms FoldView.basis
#print axioms FoldView.cleared
#print axioms FoldView.progress
#print axioms dropFold

end ForestLine.Executable
