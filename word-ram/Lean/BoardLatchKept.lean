import BoardMounted
/-!
Specialization of the fold laws for the determinant corner.
The stronger exclusion of all gate contacts is not presumed.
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
variable [IntModule P] [LE P] {sc : Scalars P}
  {units : ParityUnits.Units a.s.g Nat}

theorem Enclosed.latched (h : Enclosed a i)
    (hi : i ∈ a.shelf.axes) (act : a.Unsealed sc) (prev : units.prev=a.s.prev)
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

theorem ProtectedLinks.latched (h : ProtectedLinks a w)
    (net : Network u a mark w) (act : a.Unsealed sc) (prev : units.prev=a.s.prev)
    (f : Fork units x y c) (fr : a.shelf.Fresh (a.tag c t b)) :
    ProtectedLinks (a.clip c t b) (w.folder a c t b) := by
  have existing (i : Nat) (m : i∈w.cs) :
      SealedAt (a.clip c t b).shelf.M (w.sets i) (w.link i) :=
    SealedAt.frozen (h i m) ((h.enclosed net act.sparse m).latched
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

#print axioms Enclosed.latched
#print axioms ProtectedLinks.latched
end PortChart.Exit
