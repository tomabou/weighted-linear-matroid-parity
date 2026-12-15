import ForestMarkGate
import ForestParentContacts
/-!
# The strict passive-contact invariant

A passive contact site is a nonsender that is either an eligible
port or still idle. This includes all dormant ports of a reversed
reached unit, not just the selected entrance. Name changes on a
newly attached block need only take such sites from former passive
sites. Positive or zero advancement with the physical role shifts
cannot decrease their heights.
-/
namespace ForestLine.Executable
open Lean.Grind ParityCode ParityPrice ParityGuard ParityExplore
namespace Shelf
variable {F : Type} [Field F] {s : Shelf F} {d : Clip} {r i : Nat}

theorem axisRead {x : Nat} : x ∈ (s.applyClip d).axes ↔
    x ∈ s.axes ∨ (d.stem ≠ none ∧ (x=d.tip ∨ x=d.bud)) := by
  rw [applyClip]
  cases d.stem with
  | none => simp
  | some r =>
    dsimp only
    split <;> rw [(s.order ..).mem_iff] <;> simp <;> grind

open ParityInsert ParityProjection

theorem copiedBud (v : s.Sparse) (a : s.Fresh d) (m : i ∈ s.axes)
    (st : d.stem = some r) (hit : Touch (s.applyClip d).M i d.bud) :
    Touch s.M i d.gate := by
  obtain ⟨off,_⟩ := freed a m
  rw [applyClip,st] at hit
  dsimp only at hit
  split at hit
  · have w := prepared v a.1 a.2.1 a.2.2 d r false
    have k : d.bud ∈ (s.prepare d r false d.tip d.bud).cols :=
      List.mem_append_right _ List.mem_cons_self
    have nz := hit.resolve_right (fun z => noCross w (w.2 _ _ z).1 k)
    simp only [prepare,ParityInsert.create,Bool.false_eq_true,↓reduceIte,ParityInsert.border,ite_eq_right off] at nz
    exact .inl (Border.copied nz).2
  · have w := prepared v a.2.1 a.1 a.2.2.symm d r true
    have k : d.bud ∈ (s.prepare d r true d.bud d.tip).rows :=
      List.mem_append_right _ List.mem_cons_self
    have nz := hit.resolve_left (fun z => noCross w k (w.2 _ _ z).2)
    simp only [prepare,ParityInsert.create,↓reduceIte,ParityInsert.border,ite_eq_right off] at nz
    exact .inr (Border.copied nz).2

theorem behind (a : s.Fresh d) {j : Nat} (hi : i ∈ s.axes) (hj : j ∈ s.axes)
    (oi : d.inside i = false) (oj : d.inside j = false)
    (z : Touch (s.applyClip d).M i j) : Touch s.M i j := by
  unfold Touch at z
  rw [sameExterior a hi hj oi oj,sameExterior a hj hi oj oi] at z
  exact z

#print axioms axisRead
#print axioms copiedBud
#print axioms behind
end Shelf

namespace Book
variable {F P : Type} {s b : Book P} {A B : List Nat} {i j : Nat}
  {M N : Nat → Nat → F}

def Passive (s : Book P) (axis : List Nat) (i : Nat) :=
  i ∈ axis ∧ (s.candidate i = true ∨ s.g.role i = .idle) ∧ s.g.role i ≠ .plus

def Gap [Field F] [IntModule P] [LE P] [LT P]
    (s : Book P) (axis : List Nat) (M : Nat → Nat → F) :=
  ∀ i j, s.Passive axis i → s.Passive axis j → Outside s.g i j →
    Touch M i j → 0 < s.g.h i + s.g.h j

def Agrees [IntModule P] [LE P] [LT P] [Field F] (s : Book P) (p : Panel F (Lex P)) :=
  ∀ x r, p.g.role x = .plus → p.units.prev (p.g.block x) = some r →
    s.gate (p.g.block x) = p.atlas.gate x

variable [IntModule P] [LE P] [LT P] [Field F]
  [Std.IsLinearOrder P] [OrderedAdd P]

theorem Gap.transport (h : s.Gap A M)
    (passive : ∀ i, b.Passive B i → s.Passive A i)
    (height : ∀ i, b.Passive B i → s.g.h i ≤ b.g.h i)
    (edges : ∀ i j, b.Passive B i → b.Passive B j → Outside b.g i j →
      Touch N i j → Outside s.g i j ∧ Touch M i j) : b.Gap B N := by
  intro i j a z d e
  obtain ⟨old,m⟩ := edges i j a z d e
  have prior := h _ _ (passive _ a) (passive _ z) old m
  have l := height _ a
  have r := height _ z
  grind

theorem Gap.step (h : s.Gap A M) {δ : Lex P} (nn : 0 ≤ δ)
    (axis : B ⊆ A) (roles : b.g.role = s.g.role) (ports : b.candidate = s.candidate)
    (block : b.g.block = s.g.block) (advance : ∀ i ∈ B, b.g.h i = move (s.g.role i) (s.g.h i) δ) :
    b.Gap B M := by
  apply h.transport
  · intro i hi
    rw [Passive,roles,ports] at hi
    exact ⟨axis hi.1,hi.2⟩
  · intro i hi
    rw [advance i hi.1]
    have no := hi.2.2
    rw [roles] at no
    cases e : s.g.role i <;> rw [move] <;> grind
  · intro i j _ _ off z
    unfold Outside at off
    rw [block] at off
    exact ⟨off,z⟩

theorem Gap.reveal (h : s.Gap A M)
    (axis : B ⊆ A) (block : b.g.block = s.g.block) (price : b.g.h = s.g.h)
    (plus : ∀ i, s.g.role i = .plus → b.g.role i = .plus)
    (old : ∀ i, b.Passive B i → s.g.role i ≠ .idle → s.candidate i = true) :
    b.Gap B M := by
  apply h.transport
  · intro i p
    exact ⟨axis p.1,(Classical.em (s.g.role i = .idle)).symm.imp_left (old i p),
      fun y => p.2.2 (plus _ y)⟩
  · intro i _
    rw [price]
    exact Std.le_refl _
  · intro i j _ _ off z
    unfold Outside at off
    rw [block] at off
    exact ⟨off,z⟩

#print axioms Gap.transport
#print axioms Gap.step
#print axioms Gap.reveal
end Book
end ForestLine.Executable
