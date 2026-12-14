import PortLaneSafeStep

/-! Updating one lane has an exact frame for all other live cursors.
An old cursor is valid at the new allocator, with its original pointer;
only the selected lane needs the newly returned clone. -/
namespace PortLaneRetain
open Lean.Grind PortChart ParityCode PortDeadlineTree
open PortLaneLayout (record)
open PortIndexFootprint (Safe)
open PortDeadlineModel (HeapLayout)
set_option linter.unusedSectionVars false

theorem record_separate (base : Nat) {r q : Route d} (neq : r≠q)
    {i j : Nat} (a : i<6) (b : j<6) : record base r+i≠record base q+j := by
  intro equal
  have same : record base r=record base q := by
    unfold record at equal ⊢
    omega
  exact neq (PortLaneLayout.record_injective base same)

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] {x y : Ctrl F P}

theorem word {l : HeapLayout d} {base start k sender lane : Nat} {r q : Route d}
    {t : FiveScanIndex.Tree Nat Nat} {f : Nat → Nat} {mode : Bool}
    (step : PortLaneAdvance.Done x y l r t f start k sender lane mode)
    (stored : x.index lane=record base r)
    (lo : 100≤base) (before : record base q+5<start)
    (separate : ∀ i ∈ l.cells, i<base)
    (i : Nat) (bound : i<6)
    (only : q≠r ∨ i≠3 ∧ i≠4) :
    y.index (record base q+i)=x.index (record base q+i) := by
  have baseLo := (PortLaneLayout.interval base q).1
  apply step.lower _ (by omega) (by omega)
  · intro h; have := separate _ h; omega
  · rw [stored]
    rcases only with h | ⟨h,_⟩
    · exact record_separate base h bound (by decide)
    · by_cases e : q=r
      · subst q; omega
      · exact record_separate base e bound (by decide)
  · rw [stored]
    rcases only with h | ⟨_,h⟩
    · exact record_separate base h bound (by decide)
    · by_cases e : q=r
      · subst q; omega
      · exact record_separate base e bound (by decide)

theorem cursor {l : HeapLayout d} {base start k sender lane shift : Nat} {r q : Route d}
    {t old : FiveScanIndex.Tree Nat Nat} {f g : Nat → Nat} {foot : Nat → Prop} {mode : Bool}
    (step : PortLaneAdvance.Done x y l r t f start k sender lane mode)
    (stored : x.index lane=record base r)
    (lo : 100≤base) (before : record base q+5<start)
    (separate : ∀ i ∈ l.cells, i<base) (other : q≠r)
    (safe : Safe foot start g x.index old (x.index (record base q+4)))
    (out : ∀ i, foot i → i∉l.cells ∧ i≠record base r+3 ∧ i≠record base r+4) :
    Safe foot (start+shift) g y.index old (y.index (record base q+4)) := by
  rw [word step stored lo before separate 4 (by decide) (.inl other)]
  apply safe.transport (Nat.le_add_right _ _)
  · intro i hi il h
    obtain ⟨safe,e,g⟩ := out i h
    exact step.lower i hi il safe (stored.symm ▸ e) (stored.symm ▸ g)
  · exact fun _ => id

#print axioms cursor
end PortLaneRetain
