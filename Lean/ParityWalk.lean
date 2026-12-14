import ParityRoute

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
# Tracing a block passage through a chronological sequence of changes

The cells tracked here are logical row/column directions. The first port of a
traversal is a bud or one endpoint of a pair. A passage ending at the anchor
can suppress the second port. A backwards entrance into such a terminal passage
is not allowed to justify the pivot. A traversal through the other branch can.
No marked bit or coefficient support test occurs in the route rules.
-/
namespace ParityWalk
open Lean.Grind ParityForecast ParityRoute
variable {I R : Type}

/-- A terminal passage can require only the bud. A source outlet can be
represented by a single port. -/
inductive Leg (I : Type) where
  | through (bud exit : I)
  | tip (bud : I)

def ports : Leg I → List I
  | .through b y => [b,y]
  | .tip b => [b]

def sites (r : List (Leg I)) := r.flatMap ports

/-- A direction read off the first child of the retained branch. Both
reading directions are possible in a through child. The singleton case
keeps only the bud and does not have a backwards rule. -/
inductive Head : List (Leg I) → I → Prop where
  | forward (b y : I) (tail : List (Leg I)) : Head (.through b y :: tail) b
  | reversed (b y : I) (tail : List (Leg I)) : Head (.through b y :: tail) y
  | single (b : I) (tail : List (Leg I)) : Head (.tip b :: tail) b

theorem head_hit {r : List (Leg I)} {e : I} (h : Head r e) : e ∈ sites r := by
  cases h <;> simp [sites,ports]

/-- The first entry selected by the path description may differ from
the entrance chosen by the algorithm. A common entrance repeats a=b.
A reversed tail does not affect the head of the opposite whole branch. -/
inductive Fork (a b : I) : List (Leg I) → Prop where
  | left {l : List (Leg I)} (h : Head l a) (tail : List (Leg I)) : Fork a b (l++tail)
  | right {r : List (Leg I)} (h : Head r b) (tail : List (Leg I)) : Fork a b (r++tail)

theorem fork_hit {a b : I} {r : List (Leg I)} (h : Fork a b r) :
    a ∈ sites r ∨ b ∈ sites r := by
  cases h with
  | left h _ =>
    left
    rw [sites,List.flatMap_append]
    exact List.mem_append.mpr (.inl (head_hit h))
  | right h _ =>
    right
    rw [sites,List.flatMap_append]
    exact List.mem_append.mpr (.inl (head_hit h))

/-- Compression of a child interval. Internal exits must be retained
from the interval. At an anchor no outgoing port has to be retained. -/
inductive Contract (d : I) (r : List (Leg I)) : Leg I → Prop where
  | last : Contract d r (.tip d)
  | via (y : I) (hy : y ∈ sites r) : Contract d r (.through d y)

theorem contracted {d : I} {r : List (Leg I)} {u : Leg I} (h : Contract d r u)
    {x : I} (hx : x ∈ ports u) : x=d ∨ x ∈ sites r := by
  cases h with
  | last => exact .inl (List.mem_singleton.mp hx)
  | via y hy =>
    rcases List.mem_cons.mp hx with h|h
    · exact .inl h
    · exact .inr ((List.mem_singleton.mp h).symm ▸ hy)

def untouched [Zero R] (xs : List (I × R)) (t : List I) :=
  ∀ e ∈ xs, e.1 ∈ t → e.2 = 0

section Closure
variable [Zero R] {leaf : I → Prop} {ops : List (Op I R)} {r : List (Leg I)}

/-- A path follows the whole history, including operations not in it.
The children outside the contracted interval are carried along too. -/
inductive Walk (leaf : I → Prop) : List (Op I R) → List (Leg I) → Prop where
  | seed (r : List (Leg I)) (h : ∀ z ∈ sites r, leaf z) : Walk leaf [] r
  | restrict {ops : List (Op I R)} {r : List (Leg I)} (h : Walk leaf ops r) (t : List (Leg I))
      (sub : sites t ⊆ sites r) : Walk leaf ops t
  | rotate {ops : List (Op I R)} {r : List (Leg I)} (h : Walk leaf ops r) (d : I) (hd : d ∈ sites r)
      (xs : List (I × R)) : Walk leaf (ops ++ updates d xs) r
  | outside {ops : List (Op I R)} {r : List (Leg I)} (h : Walk leaf ops r) (d : I) (xs : List (I × R))
      (hx : untouched xs (sites r)) : Walk leaf (ops ++ updates d xs) r
  | aside {ops : List (Op I R)} {r : List (Leg I)} (h : Walk leaf ops r) (d a b : I) (w : Bool) (hd : d ∉ sites r) :
      Walk leaf (ops ++ [.pivot d a b w]) r
  | merge {ops : List (Op I R)} (pre mid post : List (Leg I)) (h : Walk leaf ops (pre++mid++post))
      (a b d : I) (w : Bool) (fork : Fork a b mid) (u : Leg I)
      (rest : Contract d mid u) (xs : List (I × R)) :
      Walk leaf (ops ++ [.pivot d a b w] ++ updates d xs) (pre++u::post)

theorem skips {d y : I} (h : Need leaf ops y) (xs : List (I × R))
    (hu : ∀ e ∈ xs, e.1 = y → e.2 = 0) : Need leaf (ops ++ updates d xs) y := by
  induction xs generalizing ops with
  | nil => simpa [updates]
  | cons e es ih =>
    rcases e with ⟨t,c⟩
    have hs : Need leaf (ops ++ [.shear t d c]) y := by
      by_cases he : y=t
      · subst t
        exact .shear h d c (fun hc => False.elim (hc (hu _ List.mem_cons_self rfl)))
      · exact .keep h _ he
    simpa [updates] using ih hs (fun _ he => hu _ (List.mem_cons_of_mem _ he))

theorem tracked (h : Walk leaf ops r) : ∀ i ∈ sites r, Need leaf ops i := by
  induction h with
  | seed r s => exact fun i hi => .seed i (s i hi)
  | restrict _ t sub ih => exact fun _ hi => ih _ (sub hi)
  | rotate _ d hd xs ih => exact fun _ hi => preserve (ih _ hd) (ih _ hi) xs
  | outside _ d xs hx ih =>
    intro i hi
    exact skips (ih _ hi) xs (fun e he eq => hx e he (eq.symm ▸ hi))
  | aside _ d a b w hd ih =>
    intro i hi
    exact .keep (ih _ hi) _ (fun he => hd ((show i=d from he) ▸ hi))
  | merge pre mid post _ a b d w f u hu xs ih =>
    intro i hi
    have sub : sites mid ⊆ sites (pre++mid++post) := by
      intro x hx
      simp only [sites,List.flatMap_append,List.mem_append]
      exact .inl (.inr hx)
    apply merge_batch ((fork_hit f).imp (fun h => ih a (sub h)) (fun h => ih b (sub h)))
    simp only [sites,List.flatMap_append,List.flatMap_cons,List.mem_append] at hi
    rcases hi with hp|hm|hs
    · exact .inr (ih i (by simp [sites,hp]))
    · exact (contracted hu hm).imp id (fun h => ih _ (sub h))
    · exact .inr (ih i (by simp [sites,hs]))

/-- Every prefix of the graft/projection sequence in a fixed block
still permits the required sender read, including after ties. -/
theorem trial (h : Walk leaf ops r) (d : I) (hd : d ∈ sites r)
    (xs : List (I × R)) (n : Nat) :
    Walk leaf (ops ++ updates d (xs.take n)) r :=
  .rotate h d hd _

end Closure
variable {leaf : I → Prop} {ops : List (Op I R)} {r : List (Leg I)}
variable [DecidableEq I] [CommRing R] [DecidableEq R]

theorem safe {ps : List I} (hl : ∀ i, leaf i → i ∈ ps) (h : Walk leaf ops r)
    {y : I} (hy : y ∈ sites r) : Good ps ((ops.foldl step (initial ps)) y) :=
  always_safe (initial_safe _) ops y (need_marked hl (tracked h y hy))

#print axioms head_hit
#print axioms fork_hit
#print axioms contracted
#print axioms skips
#print axioms tracked
#print axioms trial
#print axioms safe
end ParityWalk
