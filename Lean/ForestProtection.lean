import ForestDeskState

/-!
# Local protection survives both kinds of frontier update

* A zero-time discovery attaches to an old sender. All parents
  of the new directory were old senders, and the prior scan was
  calm; the new tight contact cannot have two occupied parents.
* In a positive step, if two parents become tight, their old sum
  was positive, so the sum of their gates was negative. Since
  clipping preserves all old entries with nonpositive slack,
  their gates cannot have acquired a contact in this step.

No separation condition on old idle pairs appears in either proof.
-/
namespace ForestLine.Executable.Book
open Lean.Grind ParityPrice ParityCode ParityGuard
variable {F P : Type} [Field F] [IntModule P] {s b : Book P}
  {M N : Nat → Nat → F} {δ : Lex P}

theorem Protected.discovery (h : s.Calm M) (block : b.g.block = s.g.block)
    (price : b.g.h = s.g.h)
    (fromOld : ∀ i r, b.g.role i = .plus → b.prev (b.g.block i) = some r →
      s.g.role r = .plus) : b.Protected M := by
  intro i j r z mi mj pi pj _ out eq hit
  unfold Outside at out
  rw [block] at out
  rw [price] at eq
  exact False.elim (h _ _ (fromOld i r mi pi) (fromOld j z mj pj) out eq hit)

variable [LE P] [Std.IsLinearOrder P] {sc : Scalars P}

theorem Links.moved (h : s.Links M) (v : s.Catalogue sc) (same : Same s.g M N)
    (new : b.g = advance s.g δ) (prev : b.prev = s.prev) (gate : b.gate = s.gate) :
    b.Links N := by
  intro i r mi pi
  rw [new] at mi
  rw [new,prev] at pi
  rw [new,gate]
  change s.g.role i = .plus at mi
  change s.prev (s.g.block i) = some r at pi
  change Touch N r (s.gate (s.g.block i))
  obtain ⟨_,lt,_,eq⟩ := v.parent _ _ mi pi
  have out : Outside s.g r (s.gate (s.g.block i)) := by
    intro e
    rw [e,(v.entrance mi pi).2] at lt
    exact Nat.lt_irrefl _ lt
  have low : s.g.h r + s.g.h (s.gate (s.g.block i)) ≤ 0 := by rw [eq]; exact Std.le_refl _
  unfold Touch
  rw [same _ _ out low,same _ _ (Ne.symm out) (by rw [AddCommMonoid.add_comm]; exact low)]
  exact h _ _ mi pi

variable [OrderedAdd P]

theorem Protected.motion (v : s.Catalogue sc) (fe : Feasible s.g M)
    (same : Same s.g M N) (positive : 0 < δ)
    (new : b.g = advance s.g δ) (prev : b.prev = s.prev) (gate : b.gate = s.gate) :
    b.Protected N := by
  intro i j r z mi mj pi pj off _ eq _ hit
  rw [new] at mi mj eq
  rw [new,prev] at pi pj
  rw [new,gate] at hit
  unfold Outside at off
  rw [new] at off
  change s.g.role i = .plus at mi
  change s.g.role j = .plus at mj
  change s.prev (s.g.block i) = some r at pi
  change s.prev (s.g.block j) = some z at pj
  change Touch N (s.gate (s.g.block i)) (s.gate (s.g.block j)) at hit
  obtain ⟨sr,_,_,eqr⟩ := v.parent _ _ mi pi
  obtain ⟨sz,_,_,eqz⟩ := v.parent _ _ mj pj
  have out : Outside s.g (s.gate (s.g.block i)) (s.gate (s.g.block j)) :=
    fun e => off (((v.entrance mi pi).2.symm.trans e).trans (v.entrance mj pj).2)
  have nonneg := positiveM (same_feasible fe same) out hit
  simp only [advance,move,sr,sz] at eq
  grind only

#print axioms Protected.discovery
#print axioms Links.moved
#print axioms Protected.motion
end ForestLine.Executable.Book
