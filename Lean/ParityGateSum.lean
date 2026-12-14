import ParityPivotDual
import ParityPeelPass

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Cancellation for a list of new gate pairs. Only their aggregate
separation counts and signed price sums matter. Individual pairs
need not be indexed by individual cuts.
-/
namespace ParityGateSum
open Lean.Grind ParityBR ParityBud ParityOptimal ParityTight ParityPeelPass

variable {V K P : Type} {S : K → V → Bool} {q : K → P} {cs : List K}
  {X Y : List V} {ys : List (Gate V)} {h : V → P}

def wires (ys : List (Gate V)) := ys.map (fun p => (p.row,p.col))

def Cover [IntModule P] [LT P] (S : K → V → Bool) (q : K → P)
    (cs : List K) (X Y : List V) (ys : List (Gate V)) :=
  ∀ k ∈ cs, 0 < q k → crosses (S k) (wires ys) = pop (S k) (X++Y) % 2

theorem count (s : V → Bool) (ys : List (Gate V)) :
    pop s (ends (wires ys)) = pop s (ys.map Gate.row) + pop s (ys.map Gate.col) := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    change pop s (y.row::y.col::ends (wires ys)) = _
    simp only [List.map_cons,pop,ih]
    omega

variable [IntModule P]

theorem charges (Q : V → V → P)
    (neg : ∀ p ∈ ys, h p.row + h p.col = -Q p.row p.col) :
    price h (ys.map Gate.row) + price h (ys.map Gate.col) = -cost Q (wires ys) := by
  induction ys with
  | nil => change (0:P) + 0 = -0; grind
  | cons y ys ih =>
    have a := ih (fun p hp => neg p (List.mem_cons_of_mem _ hp))
    have b := neg y List.mem_cons_self
    change h y.row + price h (ys.map Gate.row) + (h y.col + price h (ys.map Gate.col)) =
      -(Q y.row y.col + cost Q (wires ys))
    grind

variable [LE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P]

theorem equal_cost {es fs : List (V × V)} (nn : ∀ k ∈ cs, 0 ≤ q k)
    (eq : ∀ k ∈ cs, 0 < q k → crosses (S k) es = crosses (S k) fs) :
    cost (sep S q cs) es = cost (sep S q cs) fs := by
  induction cs with
  | nil => rw [cost_nil,cost_nil]
  | cons k cs ih =>
    rw [cost_cons,cost_cons _ _ _ _ fs,
      ih (fun i hi => nn _ (List.mem_cons_of_mem _ hi))
        (fun i hi => eq _ (List.mem_cons_of_mem _ hi))]
    by_cases pos : 0 < q k
    · rw [eq _ List.mem_cons_self pos]
    · have := nn _ List.mem_cons_self
      rw [show q k = 0 by grind,copies_zero,copies_zero]

variable [OrderedAdd P] [DecidableEq V] {G : Graph V} {support : V → V → Prop}
  {m : V → V} (d : Dual G support K P)

theorem balance (nd : (X++Y).Nodup) (mat : Match G (fun i => i ∈ X++Y) m)
    (cover : Cover d.S d.q d.cs X Y ys)
    (same : ∀ i ∈ X++Y, h i = d.h i)
    (neg : ∀ p ∈ ys, h p.row + h p.col = -sep d.S d.q d.cs p.row p.col) :
    price h ((X++ys.map Gate.col)++(Y++ys.map Gate.row)) = 0 ∧
    ∀ k ∈ d.cs, 0 < d.q k →
      pop (d.S k) ((X++ys.map Gate.col)++(Y++ys.map Gate.row)) % 2 = 0 := by
  constructor
  · obtain ⟨es,hp,am⟩ := ParityTight.enumerate nd mat
    obtain ⟨bind,cap⟩ := tight_cost d nd mat (forget d mat) hp am hp am
    have hcost : cost (sep d.S d.q d.cs) es = cost (sep d.S d.q d.cs) (wires ys) := by
      apply equal_cost d.nonneg
      intro k hk pos
      have lo := cap k hk pos
      have par := crossing_parity (d.S k) es
      rw [pop_perm _ hp] at par
      rw [cover k hk pos]
      omega
    have p := eq_edges d.h _ bind
    rw [price_perm _ hp] at p
    have keep : price h (X++Y) = price d.h (X++Y) := by
      unfold price
      rw [List.map_congr_left same]
    rw [←keep,price_append] at p
    have n := charges _ neg
    rw [price_append,price_append,price_append]
    grind
  · intro k hk pos
    have par := crossing_parity (d.S k) (wires ys)
    rw [cover k hk pos,count,pop_append] at par
    rw [pop_append,pop_append,pop_append]
    omega

#print axioms count
#print axioms charges
#print axioms equal_cost
#print axioms balance
end ParityGateSum
