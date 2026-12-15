import ForestFoldGap

/-! Exterior feasibility under a clip is a matrix-level statement. No
panel, second-collision witness, or perturbation uniqueness is required. -/
namespace ForestLine.Executable
open Lean.Grind ParityCode ParityPrice ParityGuard ParityUnits
namespace Shelf
open ParityInsert ParityProjection
variable {F : Type} [Field F] {a : Shelf F} {d : Clip} {r i : Nat}

theorem noTip (v : a.Sparse) (fresh : a.Fresh d) (m : i ∈ a.axes)
    (st : d.stem = some r) (off : d.inside i = false) :
    ¬Touch (a.applyClip d).M i d.tip := by
  intro hit
  obtain ⟨_,ib⟩ := freed fresh m
  rw [applyClip,st] at hit
  dsimp only at hit
  split at hit
  · have w := prepared v fresh.1 fresh.2.1 fresh.2.2 d r false
    have k : d.tip ∈ (a.prepare d r false d.tip d.bud).rows :=
      List.mem_append_right _ List.mem_cons_self
    have nz := hit.resolve_left (fun z => noCross w k (w.2 _ _ z).2)
    simp only [prepare,ParityInsert.create,Bool.false_eq_true,↓reduceIte,ParityInsert.border,
      ite_eq_right ib,alpha,off,ne_eq,not_true_eq_false] at nz
  · have w := prepared v fresh.2.1 fresh.1 fresh.2.2.symm d r true
    have k : d.tip ∈ (a.prepare d r true d.bud d.tip).cols :=
      List.mem_append_right _ List.mem_cons_self
    have nz := hit.resolve_right (fun z => noCross w (w.2 _ _ z).1 k)
    simp only [prepare,ParityInsert.create,↓reduceIte,ParityInsert.border,ite_eq_right ib,alpha,
      off,Bool.false_eq_true,ne_eq,not_true_eq_false] at nz

#print axioms noTip
end Shelf

namespace Book
variable {F P : Type} [Field F] [IntModule P] [LE P]
  {sc : Scalars P} {s : Book P} {u : Units s.g Nat} {x y : Nat}
  {a : Shelf F} {c : Cutout} {t d i j r : Nat}

abbrev decision (s : Book P) (c : Cutout) (t d : Nat) :=
  c.clip s.g.block s.prev (fun i => s.gate (s.g.block i)) t d

theorem opening (h : s.Catalogue sc) (prev : u.prev = s.prev)
    (f : Fork u x y c) (e : s.before c = some r) :
    s.g.block r ∉ c.keys s.g.block ∧ s.g.block (s.mouth c) ∈ c.keys s.g.block ∧
    s.g.h r + s.g.h (s.mouth c) = 0 := by
  have e' : c.parent s.g.block u.prev = some r := by rw [prev]; exact e
  have pr := f.root.2.2.trans e'
  rw [prev] at pr
  exact ⟨(f.incoming e').2.2, (h.entrance f.root.1 pr).2.symm ▸ f.root.2.1,
    (h.parent _ _ f.root.1 pr).2.2.2⟩

omit [Field F] in
theorem oldAxis (fresh : a.Fresh (s.decision c t d)) (hi : i ∈ a.axes) :
    (s.fold c t d).g.h i = s.g.h i ∧ (s.fold c t d).g.block i = c.fuse s.g.block i := by
  have free : i ≠ t ∧ i ≠ d := Shelf.freed fresh hi
  simp only [fold,ite_eq_right free.1,ite_eq_right free.2,ite_eq_right (_root_.not_or.mpr free),and_self]

omit [IntModule P] [LE P] in
theorem fused (on : s.g.block i ∈ c.keys s.g.block) :
    c.fuse s.g.block i = s.tipKey c := ite_eq_left on

theorem stemKey (s : Book P) (c : Cutout) (t d : Nat) :
    (s.fold c t d).g.block t = s.tipKey c ∧ (s.fold c t d).g.block d = s.tipKey c :=
  ⟨ite_eq_left (.inl rfl),ite_eq_left (.inr rfl)⟩

variable [Std.IsLinearOrder P] [OrderedAdd P]

omit [Std.IsLinearOrder P] [OrderedAdd P] in
theorem positiveM {M : Nat → Nat → F} (v : Feasible s.g M)
    (o : Outside s.g i j) (edge : Touch M i j) : 0 ≤ s.g.h i + s.g.h j := by
  rcases edge with edge|edge
  · exact v _ _ o edge
  rw [AddCommMonoid.add_comm]
  exact v _ _ (Ne.symm o) edge

theorem signedOld (h : s.Catalogue sc) (prev : u.prev = s.prev)
    (f : Fork u x y c) (fresh : a.Fresh (s.decision c t d))
    (v : Feasible s.g a.M) (hi : i ∈ a.axes) (hj : j ∈ a.axes)
    (oj : s.g.block j ∉ c.keys s.g.block)
    (out : Outside (s.fold c t d).g i j)
    (edge : Touch (a.applyClip (s.decision c t d)).M i j) :
    0 ≤ (s.fold c t d).g.h i + (s.fold c t d).g.h j := by
  obtain ⟨ei,bi⟩ := oldAxis fresh hi
  obtain ⟨ej,bj⟩ := oldAxis fresh hj
  rw [ei,ej]
  unfold Outside at out
  rw [bi,bj] at out
  have old : Outside s.g i j := by
    intro e
    apply out
    simp only [Cutout.fuse,e]
  by_cases good : Touch a.M i j
  · exact positiveM v old good
  have mask := Bool.eq_false_iff.mpr (mt (Shelf.inside fresh hj).mp oj)
  have bad : ¬((a.applyClip (s.decision c t d)).M i j = a.M i j ∧
        (a.applyClip (s.decision c t d)).M j i = a.M j i) := by
    intro eq
    unfold Touch at edge
    rw [eq.1,eq.2] at edge
    exact good edge
  obtain ⟨r,st,inside,left,right⟩ := Shelf.mixed fresh hi hj mask bad
  obtain ⟨ex,inc,price⟩ := opening h prev f (r:=r) st
  have on := (Shelf.inside fresh hi).mp inside
  have vp : 0 ≤ s.g.h j + s.g.h (s.mouth c) :=
    positiveM v (fun e => oj (e.symm ▸ inc)) left
  have vq : 0 ≤ s.g.h r + s.g.h i := positiveM v (fun e => ex (e.symm ▸ on)) right
  grind only

omit [Std.IsLinearOrder P] [OrderedAdd P] in
theorem signedNew (h : s.Catalogue sc) (prev : u.prev = s.prev)
    (f : Fork u x y c) (sp : a.Sparse) (fresh : a.Fresh (s.decision c t d))
    (v : Feasible s.g a.M) (hi : i ∈ a.axes) (st : s.before c = some r)
    (new : j = t ∨ j = d)
    (out : Outside (s.fold c t d).g i j)
    (edge : Touch (a.applyClip (s.decision c t d)).M i j) :
    0 ≤ (s.fold c t d).g.h i + (s.fold c t d).g.h j := by
  have bk : (s.fold c t d).g.block j = s.tipKey c :=
    new.elim (fun e => e.symm ▸ (s.stemKey c t d).1)
      (fun e => e.symm ▸ (s.stemKey c t d).2)
  obtain ⟨ei,bi⟩ := oldAxis fresh hi
  have oi : s.g.block i ∉ c.keys s.g.block := fun m => out ((bi.trans (fused m)).trans bk.symm)
  have mask := Bool.eq_false_iff.mpr (mt (Shelf.inside fresh hi).mp oi)
  rcases new with e|e <;> subst j
  · exact False.elim (Shelf.noTip sp fresh hi st mask edge)
  obtain ⟨_,inc,_⟩ := opening h prev f st
  have hit : Touch a.M i (s.mouth c) := Shelf.copiedBud sp fresh hi st edge
  have dt : d ≠ t := Ne.symm fresh.2.2
  have dg : (s.fold c t d).g.h d = s.g.h (s.mouth c) :=
    by simp only [fold,ite_eq_right dt,↓reduceIte]
  rw [ei,dg]
  exact positiveM v (fun e => oi (e.symm ▸ inc)) hit

/-- Raw exterior feasibility. Even the collision itself need not be
tight: only the physical parent height and fork geometry are used. -/
theorem foldFeasible (h : s.Catalogue sc) (prev : u.prev = s.prev)
    (f : Fork u x y c) (sp : a.Sparse) (fresh : a.Fresh (s.decision c t d))
    (v : Feasible s.g a.M) :
    Feasible (s.fold c t d).g (a.applyClip (s.decision c t d)).M := by
  intro i j out entry
  have edge : Touch (a.applyClip (s.decision c t d)).M i j := .inl entry
  obtain ⟨ai,aj⟩ := Shelf.places (Shelf.sparse sp fresh) edge
  rcases Shelf.axisRead.mp ai with hi|⟨st,ni⟩ <;>
    rcases Shelf.axisRead.mp aj with hj|⟨pt,nj⟩
  · by_cases oj : s.g.block j ∈ c.keys s.g.block
    · have oi : s.g.block i ∉ c.keys s.g.block := fun on =>
        out (((oldAxis fresh hi).2.trans (fused on)).trans
          ((oldAxis fresh hj).2.trans (fused oj)).symm)
      rw [AddCommMonoid.add_comm]
      exact signedOld h prev f fresh v hj hi oi (Ne.symm out) edge.symm
    exact signedOld h prev f fresh v hi hj oj out edge
  · obtain ⟨r,pr⟩ := Option.ne_none_iff_exists'.mp pt
    exact signedNew h prev f sp fresh v hi pr nj out edge
  · obtain ⟨r,pr⟩ := Option.ne_none_iff_exists'.mp st
    rw [AddCommMonoid.add_comm]
    exact signedNew h prev f sp fresh v hj pr ni (Ne.symm out) edge.symm
  · have pair := s.stemKey c t d
    change i=t ∨ i=d at ni
    change j=t ∨ j=d at nj
    exact False.elim (out (by rcases ni with a|a <;> rcases nj with b|b <;>
      rw [a,b] <;> grind only))

#print axioms opening
#print axioms oldAxis
#print axioms fused
#print axioms stemKey
#print axioms positiveM
#print axioms signedOld
#print axioms signedNew
#print axioms foldFeasible
end Book
end ForestLine.Executable
