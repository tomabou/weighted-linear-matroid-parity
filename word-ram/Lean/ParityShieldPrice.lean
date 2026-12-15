import ParityShieldTerm
import ParitySource

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Transport the balanced-minor equation through symmetric difference.
The input route can be witnessed by a graph matching. The output
equation is in the row and column convention of ParityShieldTerm.tight. -/
namespace ParityShieldPrice
open Lean.Grind ParityBud ParityBR ParityTight ParitySource ParityShieldTerm
variable {V K P : Type} [IntModule P]
  {S : K → V → Bool} {q : K → P} {cs : List K}
  {u a : V → P} {xs ys vs zs allV : List V} {es : List (V × V)}
  {Y D : V → Bool} {G : Graph V} {E : V → V → Prop} {m : V → V}

theorem counted (s f : V → Bool) (vs : List V) :
    pop s (vs.filter f) = countCut s f vs := by
  induction vs with
  | nil => rfl
  | cons i is ih =>
    cases e : f i <;> simp [e,pop,countCut,ih]

theorem signed (a : V → P) (f : V → Bool) (vs : List V) :
    price a (vs.filter f) = signedPrice a f vs := by
  induction vs with
  | nil => rfl
  | cons i is ih =>
    cases e : f i <;> simp [e,signedPrice] <;>
      simp only [price,List.map_cons,List.sum_cons] at * <;> grind

theorem floor (S : K → V → Bool) (q : K → P) (cs : List K) (f : V → Bool)
    (p : (vs.filter f).Perm zs) :
    floorCost S q cs zs = oddCost S q vs f cs := by
  induction cs with
  | nil => rfl
  | cons k ks ih =>
    rw [floorCost,oddCost,ih,←pop_perm _ p,counted]
    rcases (show countCut (S k) f vs % 2 = 0 ∨ countCut (S k) f vs % 2 = 1 by omega) with e|e
    · rw [e,if_neg (by decide),copies]
    · rw [e,if_pos rfl,copies,copies]; grind

theorem transport (route : (allV.filter Y).Perm vs)
    (pivot : (allV.filter D).Perm zs)
    (panel : (allV.filter (diff Y D)).Perm (xs++ys))
    (bal : price a vs = floorCost S q cs vs)
    (zero : price a zs = 0)
    (even : ∀ k ∈ cs, q k ≠ 0 → pop (S k) zs % 2 = 0)
    (row : ∀ i ∈ xs, flip a D i = -u i)
    (col : ∀ j ∈ ys, flip a D j = u j) :
    price (fun i => -u i) xs + price u ys = floorCost S q cs (xs++ys) := by
  rw [←split_price row col,←price_perm _ panel,signed,floor S q cs _ panel]
  apply witness_price
  · intro k hk ne
    rw [←counted,pop_perm _ pivot]
    exact even k hk ne
  · rw [←signed,price_perm _ pivot,zero]
  · rw [←signed,price_perm _ route,bal,floor S q cs _ route]

variable [LE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P]

theorem paid (nn : ∀ k ∈ cs, 0 ≤ q k) (p : (ends es).Perm vs)
    (cap : ∀ k ∈ cs, 0 < q k → crosses (S k) es ≤ 1) :
    cost (sep S q cs) es = floorCost S q cs vs := by
  induction cs with
  | nil => rw [floorCost,cost_nil]
  | cons k ks ih =>
    rw [cost_cons,floorCost,ih (fun _ h => nn _ (List.mem_cons_of_mem _ h))
      (fun _ h => cap _ (List.mem_cons_of_mem _ h))]
    by_cases hp : 0 < q k
    · have le := cap k List.mem_cons_self hp
      have par := crossing_parity (S k) es
      rw [pop_perm _ p] at par
      rw [show crosses (S k) es = pop (S k) vs % 2 by omega]
    · have h := nn k List.mem_cons_self
      rw [show q k = 0 by grind,copies_zero,copies_zero]

theorem graph [DecidableEq V] (d : Dual G E K P)
    (nd : vs.Nodup) (mat : Match G (fun i => i ∈ vs) m) :
    price d.h vs = floorCost d.S d.q d.cs vs := by
  obtain ⟨es,p,c⟩ := enumerate nd mat
  have cap : ∀ k ∈ d.cs, 0 < d.q k → crosses (d.S k) es ≤ 1 := by
    intro k hk pos
    exact (crossing_few _ nd p c).mpr (mat.tight _ ((d.pos _).mpr ⟨k,hk,pos,rfl⟩))
  rw [←paid d.nonneg p cap,←price_perm _ p]
  symm
  apply eq_edges
  intro e he
  have hx := p.mem_iff.mp (ends_iff.mpr ⟨e,he,.inl rfl⟩)
  have h := ((d.edge _ _).mp (mat.edge e.1 hx)).2
  rwa [(c _ he).1] at h

theorem actual [DecidableEq V] (d : Dual G E K P)
    (nd : vs.Nodup) (mat : Match G (fun i => i ∈ vs) m)
    (route : (allV.filter Y).Perm vs)
    (pivot : (allV.filter D).Perm zs)
    (panel : (allV.filter (diff Y D)).Perm (xs++ys))
    (zero : price a zs = 0)
    (even : ∀ k ∈ d.cs, 0 < d.q k → pop (d.S k) zs % 2 = 0)
    (same : ∀ i ∈ vs, a i = d.h i)
    (row : ∀ i ∈ xs, flip a D i = -u i)
    (col : ∀ j ∈ ys, flip a D j = u j) :
    price (fun i => -u i) xs + price u ys = floorCost d.S d.q d.cs (xs++ys) := by
  refine transport route pivot panel ?_ zero ?_ row col
  · rw [←graph d nd mat]
    unfold price
    rw [List.map_congr_left same]
  · intro k hk ne
    have := d.nonneg k hk
    exact even k hk (by grind)

#print axioms counted
#print axioms signed
#print axioms floor
#print axioms transport
#print axioms paid
#print axioms graph
#print axioms actual
end ParityShieldPrice
