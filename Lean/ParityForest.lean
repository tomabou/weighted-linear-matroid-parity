import ParityFork
import ParityGuard

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Derive every full sender code from local increments and parent pointers.
There is no prescribed list of paths. A unit may supply its increment
from either direction of traversal of an Outlet. Heights are read in one
common chart, including the root offset.
-/
namespace ParityForest
open ParityRoute ParityChain ParityGuard ParityNest Lean.Grind
variable {V K L P : Type} {g : Frame V K P}

structure Forest (g : Frame V K P) (L : Type) where
  ls : List L
  owner : L → K
  depth : K → Nat
  value : P → Int
  prev : K → Option V
  step : V → L → Int
  size : ∀ x, g.role x = .plus → small (step x)
  localLine : ∀ x, g.role x = .plus → ∀ i ∈ ls, step x i ≠ 0 → owner i = g.block x
  marked : ∀ x, g.role x = .plus →
    (∃ i ∈ ls, step x i ≠ 0) ∨
    (depth (g.block x) = 0 ∧ ∀ k, depth k = 0 → k = g.block x)
  distinct : ∀ x y, g.role x = .plus → g.role y = .plus → g.block x = g.block y →
    (∀ i ∈ ls, step x i = step y i) → x = y
  parent : ∀ x y, g.role x = .plus → prev (g.block x) = some y →
      g.role y = .plus ∧ depth (g.block y) < depth (g.block x)
  price : ∀ x, g.role x = .plus → value (g.h x) = code (step x) ls +
    match prev (g.block x) with
    | none => 0
    | some y => value (g.h y)

variable [DecidableEq K] (f : Forest g L)

def read : Nat → V → L → Int
  | 0, _, _ => 0
  | n+1, x, i =>
    if f.owner i = g.block x then f.step x i
    else match f.prev (g.block x) with
      | none => 0
      | some y => read n y i

theorem bounded (n : Nat) (x : V) (hx : g.role x = .plus) : small (read f n x) := by
  induction n generalizing x with
  | zero => intro i; simp [read]
  | succ n ih =>
    intro i
    rw [read]
    split
    · exact f.size x hx i
    · cases ep : f.prev (g.block x) with
      | none => simp
      | some y => exact ih y (f.parent x y hx ep).1 i

theorem earlier (n : Nat) (x : V) (hx : g.role x = .plus) (i : L)
    (hn : read f n x i ≠ 0) (ho : f.owner i ≠ g.block x) :
    f.depth (f.owner i) < f.depth (g.block x) := by
  induction n generalizing x with
  | zero => exact False.elim (hn rfl)
  | succ n ih =>
    rw [read,if_neg ho] at hn
    cases ep : f.prev (g.block x) with
    | none => simp [ep] at hn
    | some y =>
      rw [ep] at hn
      obtain ⟨p,q⟩ := f.parent x y hx ep
      by_cases eq : f.owner i = g.block y
      · rw [eq]; exact q
      · exact Nat.lt_trans (ih y p hn eq) q

theorem paid (n : Nat) (x : V) (hx : g.role x = .plus)
    (hi : f.depth (g.block x) < n) : code (read f n x) f.ls = f.value (g.h x) := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    rw [f.price x hx]
    cases ep : f.prev (g.block x) with
    | none =>
      simp only [Int.add_zero]
      apply ParityNest.code_eq
      intro i hl
      rw [read]
      split
      · rfl
      · rw [ep]
        exact Eq.symm (Classical.byContradiction (fun hn =>
          (by assumption : f.owner i ≠ g.block x) (f.localLine x hx i hl hn)))
    | some y =>
      obtain ⟨p,q⟩ := f.parent x y hx ep
      simp only
      rw [← ih y p (by omega)]
      apply code_add
      intro i hl
      rw [read]
      split
      · rename_i ho
        have hz : read f n y i = 0 := by
          apply Classical.byContradiction; intro hn
          have t := earlier f n y p i hn (by rw [ho]; intro e; rw [e] at q; omega)
          rw [ho] at t; omega
        rw [hz,Int.add_zero]
      · rename_i ho
        have hz : f.step x i = 0 := Classical.byContradiction
          (fun hn => ho (f.localLine x hx i hl hn))
        rw [hz,Int.zero_add,ep]

def paths : Paths g L where
  ls := f.ls
  coeff := fun x => read f (f.depth (g.block x)+1) x
  value := f.value
  owner := f.owner
  depth := f.depth
  bounded := fun x hx => bounded f _ x hx
  price := fun x hx => paid f _ x hx (Nat.lt_succ_self _)
  ancestors := fun x hx i _ hn ho => earlier f _ x hx i hn ho
  endpoint := by
    intro x hx
    rcases f.marked x hx with ⟨i,hi,hn⟩|hz
    · have ho := f.localLine x hx i hi hn
      exact .inl ⟨i,hi,ho,by rw [read,if_pos ho]; exact hn⟩
    · exact .inr hz
  outlet := by
    intro x y hx hy eq h
    apply f.distinct x y hx hy eq
    intro i hi
    by_cases ho : f.owner i = g.block x
    · have e := h i hi ho
      rw [read,if_pos ho,read,if_pos (ho.trans eq)] at e
      exact e
    · have a : f.step x i = 0 := Classical.byContradiction
        (fun hn => ho (f.localLine x hx i hi hn))
      have b : f.step y i = 0 := Classical.byContradiction
        (fun hn => ho ((f.localLine y hy i hi hn).trans eq.symm))
      rw [a,b]

include f in
theorem unique : Unique g := unique_from_paths (paths f)

include f in
theorem bud [IntModule P] [LE P] [LT P] [Std.IsLinearOrder P]
    [Std.LawfulOrderLT P] [OrderedAdd P] {F : Type} [Field F]
    (r z : V) (hr : g.role r = .plus) (hz : g.role z = .plus)
    (h : P) (tight : g.h r + h = 0) (a b : V → F) (pa : a r ≠ 0) (pb : b r ≠ 0) :
    ((g.h z + h = 0 ∧ a z ≠ 0) ↔ z = r) ∧ ((g.h z + h = 0 ∧ b z ≠ 0) ↔ z = r) := by
  have hh : g.h z + h = 0 → z = r := fun e => unique f z r hz hr (by grind)
  exact ⟨⟨fun e => hh e.1,fun e => e.symm ▸ And.intro tight pa⟩,
    ⟨fun e => hh e.1,fun e => e.symm ▸ And.intro tight pb⟩⟩

#print axioms bounded
#print axioms earlier
#print axioms paid
#print axioms unique
#print axioms bud
end ParityForest
