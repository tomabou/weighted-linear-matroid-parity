import PortChartNesting

/-!
# Old gate isolation is an exact matrix-row/column invariant

The old tip has no physical contact with another block. Consequently
both factors of the border update at its coordinate vanish (only
one can be enabled). We compare even the new-axis entries to their
former off-shelf zero values; no test on field genericity is used.
-/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityBare ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
open ForestLine (Touch)
variable {F P : Type} {u : Input F P} {a : Desk F P} {s : Frontline F P}
  {mark : Nat → Option Nat} {w : Books P} {i j x y k : Nat} {d : Diary}
  {L H : List Nat}

open ParityInsert ParityProjection
variable {r t b : Nat} {c : Cutout} [Field F]

def Enclosed (a : Desk F P) (i : Nat) :=
  ∀ j, Touch a.shelf.M i j → a.s.g.block i = a.s.g.block j

def Frozen (M N : Nat → Nat → F) (i : Nat) :=
  ∀ j, N i j=M i j ∧ N j i=M j i

def SealedAt (M : Nat → Nat → F) (S : Nat → Bool) (e : Nat × Nat) :=
  M e.1 e.2 ≠ 0 ∧
    (if S e.1 then
      ∀ j, S j = false → M e.1 j ≠ 0 → j = e.2
    else
      ∀ i, S i = false → M i e.2 ≠ 0 → i = e.1)

theorem SealedAt.frozen {M N : Nat → Nat → F} {S : Nat → Bool} {e : Nat × Nat}
    (h : SealedAt M S e) (fixed : Frozen M N (if S e.1 then e.1 else e.2)) :
    SealedAt N S e := by
  unfold SealedAt at *
  cases z : S e.1 with
  | true =>
    simp only [z,↓reduceIte] at h fixed ⊢
    exact ⟨by rw [(fixed _).1]; exact h.1,fun j m n => h.2 _ m (by rw [←(fixed _).1];exact n)⟩
  | false =>
    simp only [z,Bool.false_eq_true,↓reduceIte] at h fixed ⊢
    exact ⟨by rw [(fixed _).2]; exact h.1,fun j m n => h.2 _ m (by rw [←(fixed _).2];exact n)⟩

def Books.tip (w : Books P) (k : Nat) :=
  if w.sets k (w.link k).1 then (w.link k).1 else (w.link k).2

omit [Field F] in
theorem Network.tipData (h : Network u a mark w) (m : k∈w.cs) :
    w.tip k ∈ a.shelf.axes ∧ w.sets k (w.tip k) = true := by
  obtain ⟨p,q⟩ := h.axes m
  have n := (h.own k m k m).mpr rfl
  unfold Books.tip
  split
  next on => exact ⟨p,on⟩
  next off => exact ⟨q,by grind⟩

theorem ProtectedLinks.enclosed (h : ProtectedLinks a w)
    (old : Network u a mark w) (sparse : a.shelf.Sparse) (m : k∈w.cs) :
    Enclosed a (w.tip k) := by
  have p := h k m
  obtain ⟨axis,on⟩ := old.tipData m
  intro j hit
  cases y : w.sets k j with
  | true => exact old.loc.block _ m _ _ on y
  | false =>
    have row := (sparse.2 _ _ p.1).1
    have col := (sparse.2 _ _ p.1).2
    unfold Books.tip at *
    split at p
    next use =>
      rw [ite_eq_left use] at hit ⊢
      have z := hit.resolve_right (fun q => Shelf.noCross sparse row (sparse.2 _ _ q).2)
      rw [p.2 _ y z]
      exact old.inner _ m
    next use =>
      rw [ite_eq_right use] at hit ⊢
      have z := hit.resolve_left (fun q => Shelf.noCross sparse (sparse.2 _ _ q).1 col)
      rw [p.2 _ y z]
      exact (old.inner _ m).symm

theorem fixedBorder {s : ForestLine.Executable.Shelf F} {u v : Nat → F}
    (sparse : s.Sparse) (newX : t ∉ s.axes) (newY : b ∉ s.axes)
    (it : i ≠ t) (ib : i ≠ b) (hu : u i=0) (hv : v i=0) :
    Frozen s.M (border s.M t b u v) i := by
  intro j
  have x : s.M t i=0 := Classical.byContradiction fun n =>
    newX (List.mem_append_left _ (sparse.2 _ _ n).1)
  have y : s.M i b=0 := Classical.byContradiction fun n =>
    newY (List.mem_append_right _ (sparse.2 _ _ n).2)
  simp only [border,ite_eq_right it,ite_eq_right ib,hu,hv]
  constructor <;> split <;> grind

variable [IntModule P] [LE P] {sc : Scalars P}
  {units : ParityUnits.Units a.s.g Nat}

theorem Enclosed.clipped (h : Enclosed a i)
    (hi : i ∈ a.shelf.axes) (act : a.LiveState sc) (prev : units.prev=a.s.prev)
    (f : Fork units x y c) (fr : a.shelf.Fresh (a.tag c t b)) :
    Frozen a.shelf.M (a.clip c t b).shelf.M i := by
  let e := a.tag c t b
  obtain ⟨it,ib⟩ := Shelf.freed fr hi
  change Frozen a.shelf.M (a.shelf.applyClip e).M i
  rw [Shelf.applyClip]
  cases st : e.stem with
  | none => exact fun _ => ⟨rfl,rfl⟩
  | some r =>
    obtain ⟨outside,mouth,_⟩ := Book.opening act.book prev f (r:=r) st
    have nr (on : e.inside i=true) : ¬Touch a.shelf.M i r := by
      intro z
      exact outside ((h _ z) ▸ (Shelf.inside fr hi).mp on)
    have ng (off : e.inside i=false) : ¬Touch a.shelf.M i e.gate := by
      intro z
      have j : a.s.g.block e.gate∈c.keys a.s.g.block := mouth
      exact Bool.false_ne_true (off.symm.trans ((Shelf.inside fr hi).mpr ((h _ z).symm ▸ j)))
    dsimp only
    split
    · simp only [Shelf.prepare,ParityInsert.create,Bool.false_eq_true,↓reduceIte]
      apply fixedBorder act.sparse fr.1 fr.2.1 it ib
      · unfold external
        split
        · rfl
        next off => exact Classical.byContradiction fun n=>ng (Bool.eq_false_iff.mpr off) (.inl n)
      unfold alpha
      split
      next on =>
        have z : a.shelf.M r i=0 := Classical.byContradiction fun n=>nr on (.inr n)
        rw [z]
        grind
      rfl
    simp only [Shelf.prepare,ParityInsert.create,↓reduceIte]
    apply fixedBorder act.sparse fr.2.1 fr.1 ib it
    · unfold alpha
      split
      next on =>
        have z : turn a.shelf.M r i=0 := Classical.byContradiction fun n=>nr on (.inl n)
        rw [z]
        grind
      rfl
    unfold external
    split
    · rfl
    next off => exact Classical.byContradiction fun n=>ng (Bool.eq_false_iff.mpr off) (.inr n)

theorem exposedOutside (sp : a.shelf.Sparse) (fr : a.shelf.Fresh (a.tag c t b))
    (st : a.s.before c=some r) (off : area a c t j=false)
    (hit : Touch (a.clip c t b).shelf.M j t) : j=b := by
  have m := (Shelf.places (Shelf.sparse sp fr) hit).1
  rcases Shelf.axisRead.mp m with old|⟨_,new⟩
  · have o : (a.tag c t b).inside j=false :=
      Bool.eq_false_iff.mpr (fun h => Bool.false_ne_true
        (off.symm.trans (decide_eq_true (Or.inr ⟨old,(Shelf.inside fr old).mp h⟩))))
    exact False.elim (Shelf.noTip sp fr old st o hit)
  exact new.resolve_left (fun e => Bool.false_ne_true
    (off.symm.trans (e.symm ▸ atTip a c t)))

theorem newSealed (sp : a.shelf.Sparse) (fr : a.shelf.Fresh (a.tag c t b))
    (st : a.s.before c=some r) :
    SealedAt (a.clip c t b).shelf.M (area a c t) (joint a t b r) := by
  change SealedAt (a.shelf.applyClip (a.tag c t b)).M _ _
  have stem : (a.tag c t b).stem=some r := st
  by_cases h : r∈a.shelf.rows
  · simp only [SealedAt,joint,ite_eq_left h,atTip,↓reduceIte]
    refine ⟨?_,fun j off hit => exposedOutside sp fr st off (.inr hit)⟩
    simp only [Shelf.applyClip,stem,ite_eq_left h,Shelf.prepare,ParityInsert.create,
      Bool.false_eq_true,↓reduceIte]
    exact ParityInsert.unit _ _ _ _ _
  simp only [SealedAt,joint,ite_eq_right h,atBud fr,Bool.false_eq_true,↓reduceIte]
  refine ⟨?_,fun j off hit => exposedOutside sp fr st off (.inl hit)⟩
  simp only [Shelf.applyClip,stem,ite_eq_right h,Shelf.prepare,ParityInsert.create,↓reduceIte]
  exact ParityInsert.unit _ _ _ _ _

theorem ProtectedLinks.folded (h : ProtectedLinks a w)
    (net : Network u a mark w) (act : a.LiveState sc) (prev : units.prev=a.s.prev)
    (f : Fork units x y c) (fr : a.shelf.Fresh (a.tag c t b)) :
    ProtectedLinks (a.clip c t b) (w.folder a c t b) := by
  have existing (i : Nat) (m : i∈w.cs) :
      SealedAt (a.clip c t b).shelf.M (w.sets i) (w.link i) :=
    SealedAt.frozen (h i m) ((h.enclosed net act.sparse m).clipped
      (net.tipData m).1 act prev f fr)
  unfold Books.folder
  dsimp only
  cases st : a.s.before c with
  | none => exact existing
  | some r =>
    let k := Desk.spare w.cs
    let p := install w.p a.s.g.h (a.tag c t b)
    let W := w.attach k (area a c t) (joint a t b r) p
    have new : k∉w.cs := fun m => Nat.lt_irrefl _ (Desk.spareGt m)
    intro i m
    change SealedAt (a.clip c t b).shelf.M (W.sets i) (W.link i)
    rcases List.mem_cons.mp m with eq|old
    · subst i
      rw [show W.sets k=area a c t from ite_eq_left rfl,
        show W.link k=joint a t b r from ite_eq_left rfl]
      exact newSealed act.sparse fr st
    rw [show W.sets i=w.sets i from (Books.atOld new old).2.1,
      show W.link i=w.link i from (Books.atOld new old).1]
    exact existing i old

#print axioms SealedAt.frozen
#print axioms Network.tipData
#print axioms ProtectedLinks.enclosed
#print axioms fixedBorder
#print axioms Enclosed.clipped
#print axioms exposedOutside
#print axioms newSealed
#print axioms ProtectedLinks.folded
end PortChart.Exit
