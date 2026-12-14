import RouteDual

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Transport a receiver and its odd traces when new names are reserved
outside the present axes. The worlds in the local cut tests are
explicitly bounded by the old axes.
-/
namespace RouteLocal
open Lean.Grind ParityExplore ParityBR ParityBRUnique ParitySenderPair
  ParitySenderCuts RouteDual

variable {F Q : Type} [Field F] [IntModule Q] [LE Q] [LT Q]
  {p : Panel F Q} {s : Nat → Nat → Bool} {W J : List Nat} {v : Nat}

theorem missing (a : Agree p s) (sub : J ⊆ axis p) (h : Unique p.graph (holes J v)) :
    Unique (graph p s) (holes J v) := by
  let L := J.filter fun i => decide (i ≠ v)
  have eq (i : Nat) : holes J v i ↔ i ∈ L := by simp [L,holes]
  have small : L ⊆ axis p := fun _ m => sub (List.mem_filter.mp m).1
  exact retype (fun i => (eq i).symm) (unique a small (retype eq h))

theorem port (a : Agree p s) (small : W ⊆ axis p) (sub : J ⊆ axis p)
    (mem : v ∈ J) (h : Port p.graph W J v) : Port (graph p s) W J v := by
  refine ⟨h.nd,h.odd,⟨missing a sub h.child.unique,?_,?_⟩⟩
  · rintro _ ⟨k,hk,pos,rfl⟩ i hi ci j hj cj
    rw [a _ hk i (sub hi)] at ci
    rw [a _ hk j (small hj)] at cj
    exact h.child.localCut _ ((p.dual.pos _).mpr ⟨k,hk,pos,rfl⟩) i hi ci j hj cj
  · rintro _ ⟨k,hk,pos,rfl⟩ cv
    rw [a _ hk v (sub mem)] at cv
    obtain ⟨xs,nd,odd,eq⟩ := h.child.odd _ ((p.dual.pos _).mpr ⟨k,hk,pos,rfl⟩) cv
    refine ⟨xs,nd,odd,fun i => ?_⟩
    rw [eq]
    apply and_congr_right
    intro hi
    dsimp only
    rw [a _ hk i (sub hi)]

theorem one (a : Agree p s) (small : W ⊆ axis p) (h : OneCut p.graph W J) :
    OneCut (graph p s) W J := by
  rcases h with few | ⟨c,hc,eq⟩
  · exact .inl few
  obtain ⟨k,hk,pos,rfl⟩ := (p.dual.pos _).mp hc
  refine .inr ⟨_,⟨k,hk,pos,rfl⟩,?_⟩
  intro i hi
  change s k i = true ↔ i ∈ J
  rw [a _ hk i (small hi)]
  exact eq i hi

theorem mark (a : Agree p s) (sub : J ⊆ axis p)
    (h : ∀ t, p.graph.pos (fun i => t i = true) → Odd t J)
    (t : Nat → Bool) (pos : (graph p s).pos (fun i => t i = true)) : Odd t J := by
  obtain ⟨k,hk,hp,e⟩ := pos
  have eq : t = s k := by
    funext i
    have hi := congrFun e i
    cases e₁ : t i <;> cases e₂ : s k i <;> simp [e₁,e₂] at hi ⊢
  rw [eq]
  unfold Odd
  rw [count a sub hk]
  exact h _ ((p.dual.pos _).mpr ⟨k,hk,hp,rfl⟩)

#print axioms missing
#print axioms port
#print axioms one
#print axioms mark
end RouteLocal
