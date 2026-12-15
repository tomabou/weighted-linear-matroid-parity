import ParityPriceClosed
import ParityGrowthSolve

/-!
Reusable executable minimum-deadline scan. The scan is over the precise
row and column lists, not a field-specific oracle and not a proof by
choice. Its cost is dense; no accelerated machine bound is claimed.
-/
namespace BoardFlux
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ParityBud ParityGuard ParityProgressNext ParityEnumerate
variable {F P : Type}

namespace Clock
def panel (B N : List Nat) := B.flatMap fun i => N.map fun j => (i,j)

variable [IntModule P] [LE P] [DecidableLE P] [Field F] [DecidableEq F]
  (g : Frame Nat Nat (Lex P)) (M : Nat → Nat → F) (sc : Scalars P)
  (B N : List Nat)

def usable (p : Nat × Nat) : Bool :=
  let i := p.1
  let j := p.2
  decide (g.block i ≠ g.block j ∧ ¬ g.h i + g.h j ≤ 0 ∧
    ((g.role i = .plus ∧ g.role j = .plus) ∨
     (g.role i = .plus ∧ g.role j = .idle) ∨
     (g.role i = .idle ∧ g.role j = .plus)) ∧ M i j ≠ 0)

def due (p : Nat × Nat) := deadline g p.1 p.2

def delta : Option (Lex P) :=
  (best (usable g M) (due g) (panel B N)).map (fun e => half sc (due g e))

variable [Std.IsLinearOrder P] [OrderedAdd P] {δ : Lex P}

omit [OrderedAdd P] in
theorem usableIff (i j : Nat) : usable g M (i,j) = true ↔
    Candidate g i j ∧ M i j ≠ 0 := by
  simp only [usable,decide_eq_true_eq,Candidate,Outside,Converging]
  grind

theorem scanned (support : ∀ i j, M i j ≠ 0 → i ∈ B ∧ j ∈ N)
    (e : First g (limit []) M (δ+δ)) :
    delta g M sc B N = some δ := by
  obtain ⟨i,j,c,q,nz⟩ := e.1.resolve_left (by simp [limit])
  obtain ⟨hi,hj⟩ := support i j nz
  have inside : (i,j) ∈ panel B N := by simp [panel,hi,hj]
  have ok := (usableIff g M i j).mpr ⟨c,nz⟩
  have result := best_spec (usable g M) (due g) (panel B N)
  unfold delta
  cases z : best (usable g M) (due g) (panel B N) with
  | none => rw [z] at result; exact False.elim (result _ inside ok)
  | some p =>
    obtain ⟨x,y⟩ := p
    rw [z] at result
    obtain ⟨_,allow,least⟩ := result
    obtain ⟨can,entry⟩ := (usableIff g M x y).mp allow
    have lo : δ+δ ≤ due g (x,y) := e.2 _ (.inr ⟨x,y,can,rfl,entry⟩)
    have hi' := least _ inside ok
    change due g (i,j) = _ at q
    have a := halves sc (due g (x,y))
    rw [Option.map_some]
    congr 1
    grind
#print axioms usableIff
#print axioms scanned

end Clock
end BoardFlux
