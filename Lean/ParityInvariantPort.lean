import ParityInvariantPrice
import ParityShieldPort

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-! The old guard requires only a local table of historical outlet digits
on actual exterior contacts. Freshly hidden tips and dead slots need no
sender role or tightness assumption. -/
namespace ParityInvariantPort
open Lean.Grind ParityCode ParityBud ParityCollision ParityPeelPass
  ParityConnectGate ParityShieldPort ParityNest

variable {F P Q : Type} [Field F] [DecidableEq F] [IntModule Q]
  [LE Q] [LT Q] [DecidableEq Q] {u : Input F P} {B B' : List Nat}
  {cs : List Nat} {S : Nat → Nat → Bool} {g : Nat → Gate Nat}
  {k j i : Nat} {p : Gate Nat}

theorem ancestor (lam : Laminar S cs) (a : Ports S cs g k)
    (inner : inside (g k) i) (m : j ∈ cs) (has : S j (bud (g k)) = true) :
    S j i = true := by
  have si := (a.same _).mp inner
  have l := (side a).1
  have r := (side a).2
  have b : S k (bud (g k)) = false := by cases h : (g k).tipRow <;> simp [bud,h,l,r]
  have ne : j ≠ k := fun eq => by subst j; rw [b] at has; contradiction
  have same := a.other _ m ne
  rcases lam _ a.mem _ m with sub|sub|sep
  · exact sub i si
  · have := sub _ has
    grind
  · have f := sep (g k).row
    have x := sep (g k).col
    unfold bud at has
    split at has <;> grind

def Contact (M : Nat → Nat → F) (X C : List Nat) (p : Gate Nat) (i : Nat) :=
  (p.tipRow = true ∧ i ∈ X ∧ useR p i ∧ ∃ j ∈ C, ¬inside p j ∧ M i j ≠ 0) ∨
  (p.tipRow = false ∧ i ∈ C ∧ useC p i ∧ ∃ j ∈ X, ¬inside p j ∧ M j i ≠ 0)

variable {M : Nat → Nat → F} {X C : List Nat}

omit [DecidableEq F] in
theorem within (m : Contact M X C p i) : inside p i ∧ i ≠ bud p := by
  rcases m with ⟨a,_,h,_⟩|⟨a,_,h,_⟩
  · refine ⟨h.1.trans a.symm,?_⟩
    simp only [bud,a,↓reduceIte]
    intro eq
    subst i
    have := h.1
    rw [p.mc] at this
    contradiction
  · refine ⟨h.1.trans a.symm,?_⟩
    simp only [bud,a,Bool.false_eq_true,↓reduceIte]
    intro eq
    subst i
    have := h.1
    rw [p.mr] at this
    contradiction

theorem limit {ls : List Nat} {area : Nat → Prop} {h : Nat → Int}
    {active ports : Nat → Prop} {d : Nat} (o : Outlet ls h area d ports)
    (sub : ∀ i, active i → ports i) : Nonempty (Outlet ls h area d active) :=
  ⟨⟨o.dig,fun i => o.free (sub _ i),fun i m => o.size i (sub _ m),
    fun i m => o.nonzero i (sub _ m),fun i m => o.support i (sub _ m),
    fun i m => o.sum i (sub _ m),fun i j x y => o.unique i j (sub _ x) (sub _ y)⟩⟩

variable (z : Collision u B B' Q)
def exposed (k : Nat) :=
  Contact z.M (B++(z.D++z.U)) (z.N++(z.E++z.W)) (z.gate k)

def read (k : Nat) (value : Q → Int) :=
  alt z.dual.S z.dual.q z.dual.cs z.dual.h (bud (z.gate k)) value

/-- The stored chart can have a different origin and more ports than the
live panel. In particular no injectivity on all incidental dummy labels
is required of the physical price function. -/
structure Chart (z : Collision u B B' Q) (k : Nat) where
  value : Q → Int
  cancel : ∀ x y, x+y = 0 → value x + value y = 0
  piece : ParityUnits.Piece Nat z.units.ls
  covered : ∀ y, exposed z k y → piece.ports y
  relative : ∀ y, exposed z k y →
    read z k value (bud (z.gate k)) + read z k value y = piece.h piece.stem + piece.h y

theorem stored {k : Nat} (w : Chart z k) :
    Nonempty (Outlet z.units.ls (read z k w.value) w.piece.area
      (bud (z.gate k)) (exposed z k)) := by
  obtain ⟨d⟩ := limit w.piece.proof w.covered
  exact ⟨rebase d _ _ (fun m => (within m).2 rfl) w.relative⟩

theorem fromChart {k : Nat} (hk : k ∈ z.old) (w : Chart z k) :
    ParityShieldCarry.Guard z.M (B++(z.D++z.U)) (z.N++(z.E++z.W))
      (sep z.dual.S z.dual.q z.dual.cs) z.dual.h (z.gate k) := by
  obtain ⟨o⟩ := stored z w
  apply guard w.cancel o
  · exact fun _ e _ => ancestor z.slots.lam
      (z.slots.ports k (List.mem_append_left _ hk)) (within e).1
  · exact fun a _ hx used y hy outside nz => .inl ⟨a,hx,used,y,hy,outside,nz⟩
  · exact fun a _ hx used y hy outside nz => .inr ⟨a,hx,used,y,hy,outside,nz⟩

theorem guardAll (charts : ∀ k ∈ z.old, Nonempty (Chart z k)) : Guarded z := by
  intro p hp
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hp
  obtain ⟨w⟩ := charts k hk
  exact fromChart z hk w

/- Actual normalized tables already exclude the bud as the neighbor.
Therefore port coverage at this boundary only requires genuine escapes. -/
omit [DecidableEq F] in
theorem normalized {ports : Nat → Prop} (full : Full M p)
    (r : p.tipRow = true → ∀ i ∈ X, useR p i → ∀ j ∈ C, ¬inside p j → j ≠ p.col →
      M i j ≠ 0 → ports i)
    (c : p.tipRow = false → ∀ j ∈ C, useC p j → ∀ i ∈ X, ¬inside p i → i ≠ p.row →
      M i j ≠ 0 → ports j) (y : Nat) (e : Contact M X C p y) : ports y := by
  rcases e with ⟨t,hi,yr,j,hj,out,m⟩|⟨t,hj,yc,i,hi,out,m⟩
  · exact r t _ hi yr j hj out (fun eq => m (eq ▸ full.2.2 _ yr.1 yr.2)) m
  · exact c t _ hj yc i hi out (fun eq => m (eq ▸ full.2.1 _ yc.1 yc.2)) m

#print axioms ancestor
#print axioms within
#print axioms limit
#print axioms stored
#print axioms fromChart
#print axioms guardAll
#print axioms normalized
end ParityInvariantPort
