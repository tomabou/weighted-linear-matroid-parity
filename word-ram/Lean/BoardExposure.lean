import BoardRestoreIf
import BoardReflect
/-!
The raw geometric proxy need coincide with the stored exterior ledger
only on candidate coordinates and endpoints of exterior support.
A fresh opening additionally needs agreement on the releasing block.
-/
namespace BoardCalendar.Log
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable
open ForestLine (Touch)
variable {F P : Type} [Field F] [IntModule P] {s : Log F P}
  {i j d t r x y k : Nat} {b : RebuildLive.State F (Lex P)}
  {δ : Lex P} {f : Nat → Lex P}

structure Agrees (s : Log F P) (f : Nat → Lex P) : Prop where
  candidate : ∀ i, s.desk.s.candidate i = true → f i = s.desk.s.g.h i
  touch : ∀ i j, Outside s.desk.s.g i j → Touch s.desk.shelf.M i j → f i = s.desk.s.g.h i

omit [Field F] in
theorem tickBack : (s.before b δ).tick δ = (s.tick δ).recolor (BoardHeight.h b) := by
  have eq : ((s.before b δ).tick δ).desk.s.g.h = BoardHeight.h b := by
    funext i
    change move (s.desk.s.g.role i) (move (s.desk.s.g.role i) (BoardHeight.h b i) (-δ)) δ = _
    cases s.desk.s.g.role i <;> simp only [move] <;> grind only
  change ((s.tick δ).recolor ((s.before b δ).tick δ).desk.s.g.h) = _
  rw [eq]

theorem earlierEq (same : (s.tick δ).Agrees (BoardHeight.h b)) :
    s.Agrees (s.earlier b δ) := by
  have eq (i : Nat) (e : BoardHeight.h b i = (s.tick δ).desk.s.g.h i) :
      s.earlier b δ i = s.desk.s.g.h i := by
    unfold earlier
    rw [e]
    change move (s.desk.s.g.role i) (move (s.desk.s.g.role i) (s.desk.s.g.h i) δ) (-δ) = _
    cases s.desk.s.g.role i <;> simp only [move] <;> grind only
  exact ⟨fun i h => eq i (same.candidate i h),fun i j x y => eq i (same.touch i j x y)⟩

namespace Agrees
variable [LE P] {sc : Scalars P}
  (h : s.Agrees f) (v : s.desk.s.Catalogue sc)
include h v

theorem sender (e : s.desk.s.g.role i = .plus) : f i = s.desk.s.g.h i :=
  h.candidate _ (v.candidate e)

theorem reverse
    {n : ForestChain.Node Nat s.desk.s.ls (s.desk.s.Own k)}
    (o : s.desk.s.Backward sc k d n) : (s.recolor f).desk.s.Backward sc k d n := by
  refine ⟨o.parent,o.names,o.ports,o.stem,o.entry,?_,o.normal⟩
  intro a m
  have eq := h.candidate _ ((o.ports _).mpr (.inl m)).1
  have stem := h.sender v ((o.names _).mpr rfl).1
  change ParityPriceRead.Enc sc (f a - -f d) _
  rw [eq,stem]
  exact o.price _ m

theorem catalogue :
    (s.recolor f).desk.s.Catalogue sc := by
  constructor
  · intro x sx
    change s.desk.s.g.role x = .plus at sx
    rcases v.card _ sx with ⟨n,o⟩|⟨z,n,o⟩
    · refine .inl ⟨n,o.names,o.ports,?_,o.normal⟩
      intro a m
      have eq := h.candidate _ ((o.ports _).mpr (.inl m)).1
      have peq : (s.recolor f).desk.s.input (s.desk.s.prev (s.desk.s.g.block x)) =
          s.desk.s.input (s.desk.s.prev (s.desk.s.g.block x)) := by
        cases pa : s.desk.s.prev (s.desk.s.g.block x) with
        | none => rfl
        | some r => exact h.sender v (v.parent _ _ sx pa).1
      change ParityPriceRead.Enc sc
        (f a - (s.recolor f).desk.s.input (s.desk.s.prev (s.desk.s.g.block x))) _
      rw [eq,peq]
      exact o.price a m
    exact .inr ⟨z,n,h.reverse v o⟩
  intro x r sx pa
  obtain ⟨sr,level,np,tight⟩ := v.parent x r sx pa
  refine ⟨sr,level,np,?_⟩
  change f r + f (s.desk.s.gate (s.desk.s.g.block x)) = 0
  rw [h.sender v sr,h.candidate _ (v.entrance sx pa).1]
  exact tight


omit v
theorem dual (old : Feasible s.desk.s.g s.desk.shelf.M) :
    Feasible (s.recolor f).desk.s.g (s.recolor f).desk.shelf.M := by
  intro i j off nz
  change 0 ≤ f i + f j
  rw [h.touch i j off (.inl nz),h.touch j i (Ne.symm off) (.inr nz)]
  exact old _ _ off nz

theorem live (old : s.desk.LiveState sc) : (s.recolor f).desk.LiveState sc := by
  refine ⟨old.sparse,h.catalogue old.book,old.links,old.bound,?_,h.dual old.dual,old.active,old.idle⟩
  intro a c r z ma mc pa pc sep out eq hit
  change f r + f z = 0 at eq
  rw [h.sender old.book (old.book.parent _ _ ma pa).1,
    h.sender old.book (old.book.parent _ _ mc pc).1] at eq
  exact old.protect a c r z ma mc pa pc sep out eq hit

theorem unsealed (old : s.desk.Unsealed sc) : (s.recolor f).desk.Unsealed sc := by
  refine ⟨old.sparse,h.catalogue old.book,old.links,old.bound,?_,h.dual old.dual,old.active,old.idle⟩
  intro a c r z ma mc pa pc sep out eq hit
  change f r + f z = 0 at eq
  rw [h.sender old.book (old.book.parent _ _ ma pa).1,
    h.sender old.book (old.book.parent _ _ mc pc).1] at eq
  exact old.corner a c r z ma mc pa pc sep out eq hit

omit [IntModule P] [LE P] in
theorem opposed : (s.recolor f).Agrees s.desk.s.g.h :=
  ⟨fun _ i => (h.candidate _ i).symm,fun _ _ o e => (h.touch _ _ o e).symm⟩

#print axioms live
#print axioms unsealed
end Agrees

end BoardCalendar.Log
