import ParityNavigate

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! An additional family of entry panels. Each branch of an entry panel
returns to the original engine, whose bounded searches are preserved. -/
namespace ExtraEngine
open Lean.Grind ParityCollision ParityLayout ParityCode ParityExplore ParityDial ParityHunt

structure Addon (F Q S T W : Type) [Field F] [IntModule Q] [LE Q] [LT Q] where
  view : W → Panel F Q
  combine : W → Nat → Nat → T
  expose : W → Nat → Nat → T
  augment : W → Nat → Nat → S

variable {F P Q S T W : Type} [Field F] [IntModule Q] [LE Q] [LT Q]

def lift (d : Engine F Q S T) (a : Addon F Q S T W) : Engine F Q (S ⊕ W) (T ⊕ W) where
  read := Sum.elim d.read (fun w => (a.view w).B)
  start := Sum.elim (fun s => .inl (d.start s)) Sum.inr
  view := Sum.elim d.view a.view
  combine t i j := .inl (Sum.elim d.combine a.combine t i j)
  expose t i j := .inl (Sum.elim d.expose a.expose t i j)
  schedule := Sum.elim d.schedule (fun _ =>
    ⟨[],[],[],fun _ => (0,0),[],[],fun _ => .idle,fun _ => 0,[]⟩)
  refresh t x M := Sum.elim (fun z => .inl (d.refresh z x M)) Sum.inr t
  augment t i j := .inl (Sum.elim d.augment a.augment t i j)

def more (I : S → Prop) : S ⊕ W → Prop := Sum.elim I (fun _ => True)

variable [DecidableEq F] [DecidableEq Q]

theorem sweep (d : Engine F Q S T) (a : Addon F Q S T W) (n : Nat) (t : T) :
    ParityHunt.sweep (lift d a) n (.inl t) = .inl (ParityHunt.sweep d n t) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [ParityHunt.sweep, ParityHunt.sweep]
    have view : (lift d a).view (.inl t) = d.view t := rfl
    rw [view]
    cases meet (d.view t) with
    | some pair =>
      obtain ⟨i,j⟩ := pair
      dsimp only
      split
      · exact ih (d.combine t i j)
      · rfl
    | none =>
      dsimp only
      cases discover (d.view t) with
      | none => rfl
      | some pair =>
        obtain ⟨i,j⟩ := pair
        exact ih (d.expose t i j)

variable [DecidableLE Q]

theorem next (u : Input F P) (d : Engine F Q S T) (a : Addon F Q S T W) (t : T) (x : Q) :
    ParityNavigate.next u (lift d a) (.inl t) x = .inl (ParityNavigate.next u d t x) :=
  sweep d a (8 * (lines u).length + 2) (d.refresh t x (nextMatrix (d.view t) (d.schedule t) x))

#print axioms sweep
#print axioms next
end ExtraEngine
