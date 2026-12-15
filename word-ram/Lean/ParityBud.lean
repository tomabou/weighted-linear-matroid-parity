import Std

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
# Untouched buds, §7.1

Two local ingredients for the weighted parity argument. Prices are in a linearly
ordered additive group. Matrix scalars are in a possibly different field, of any
characteristic. Vertex and cut indices have no ordering or finiteness assumptions.
The finite lists of cuts and matching edges are explicit.

The matching theorem starts with the term obtained by a cofactor expansion.
It does not construct that term from a matrix inverse. In the normalization
theorem, separation and strictness are inputs from the blossom representation
and the perturbation argument. No claim about reachability is made here.
-/

namespace ParityBud

open Lean.Grind

variable {V K P : Type}

/-- Endpoints with multiplicities, used to state perfect coverage by a matching. -/
def ends : List (V × V) → List V
  | [] => []
  | (x,y)::m => x :: y :: ends m

def pop (s : V → Bool) : List V → Nat
  | [] => 0
  | x::zs => (s x).toNat + pop s zs

def crosses (s : V → Bool) : List (V × V) → Nat
  | [] => 0
  | (x,y)::m => (if s x = s y then 0 else 1) + crosses s m

theorem pop_perm (s : V → Bool) {xs ys : List V} (h : xs.Perm ys) :
    pop s xs = pop s ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [pop, ih]
  | swap x y l => simp only [pop]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem crossing_parity (s : V → Bool) (m : List (V × V)) :
    crosses s m % 2 = pop s (ends m) % 2 := by
  induction m with
  | nil => rfl
  | cons e m ih =>
    rcases e with ⟨x,y⟩
    cases hx : s x <;> cases hy : s y <;>
      simp [crosses, ends, pop, hx, hy] <;> omega

theorem crossed {s : V → Bool} {m : List (V × V)} {e : V × V}
    (he : e ∈ m) (hc : s e.1 ≠ s e.2) : 0 < crosses s m := by
  induction m with
  | nil => simp at he
  | cons p m ih =>
    rcases p with ⟨u,v⟩
    rcases List.mem_cons.mp he with h|h
    · subst e
      simp [crosses, hc]
      omega
    · have := ih h
      simp only [crosses]
      omega

section Prices
variable [IntModule P]

def price (a : V → P) (zs : List V) : P := (zs.map a).sum

theorem price_perm (a : V → P) {xs ys : List V} (h : xs.Perm ys) :
    price a xs = price a ys := by
  unfold price
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.map_cons, List.sum_cons, ih]
  | swap x y l => simp only [List.map_cons, List.sum_cons]; grind
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

def copies (q : P) : Nat → P
  | 0 => 0
  | n+1 => q + copies q n

/-- Sum of the prices of all cuts separating the two endpoints. -/
def sep (s : K → V → Bool) (w : K → P) : List K → V → V → P
  | [], _, _ => 0
  | c::cs, x, y => (if s c x = s c y then 0 else w c) + sep s w cs x y

def cost (Q : V → V → P) : List (V × V) → P
  | [] => 0
  | (x,y)::m => Q x y + cost Q m

theorem cost_nil (s : K → V → Bool) (w : K → P) (m : List (V × V)) :
    cost (sep s w []) m = 0 := by
  induction m with
  | nil => rfl
  | cons e m ih =>
    rcases e with ⟨x,y⟩
    rw [cost, ih, sep]
    grind

/-- Count a cut once for each crossing edge, interchanging the two finite sums. -/
theorem cost_cons (s : K → V → Bool) (w : K → P) (c : K) (cs : List K)
    (m : List (V × V)) :
    cost (sep s w (c::cs)) m = copies (w c) (crosses (s c) m) + cost (sep s w cs) m := by
  induction m with
  | nil => simp only [cost, crosses, copies]; grind
  | cons e m ih =>
    rcases e with ⟨x,y⟩
    rw [cost, ih]
    by_cases h : s c x = s c y
    · simp only [cost, sep, crosses, if_pos h, Nat.zero_add]
      grind
    · simp only [cost, sep, crosses, if_neg h, Nat.one_add, copies]
      grind


variable [LE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem copies_nonneg {q : P} (hq : 0 ≤ q) (n : Nat) : 0 ≤ copies q n := by
  induction n with
  | zero => rw [copies]; grind
  | succ n ih => rw [copies]; grind

theorem copies_two {q : P} (hq : 0 ≤ q) {n : Nat} (hn : 2 ≤ n) :
    q + q ≤ copies q n := by
  match n with
  | 0 | 1 => omega
  | k+2 =>
    rw [copies, copies]
    have := copies_nonneg hq k
    grind

theorem cut_floor {s : V → Bool} {q : P} {x y : V} {zs : List V}
    {m : List (V × V)} (hc : (ends m).Perm (x::y::zs))
    (hq : 0 ≤ q) (heven : 0 < q → pop s zs % 2 = 0) :
    (if s x = s y then 0 else q) ≤ copies q (crosses s m) := by
  split
  · exact copies_nonneg hq _
  · rename_i h
    have hodd : 0 < q → crosses s m % 2 = 1 := by
      intro hq'
      have H := heven hq'
      rw [crossing_parity, pop_perm s hc, pop, pop]
      cases hx : s x <;> cases hy : s y <;> simp_all <;> omega
    cases count : crosses s m with
    | zero =>
      rw [count] at hodd
      rw [copies]
      have : ¬ 0 < q := by intro h'; have := hodd h'; omega
      grind
    | succ n =>
      rw [copies]
      have := copies_nonneg hq n
      grind

theorem cost_floor {s : K → V → Bool} {w : K → P} {cs : List K}
    {x y : V} {zs : List V} {m : List (V × V)}
    (hc : (ends m).Perm (x::y::zs))
    (hn : ∀ c ∈ cs, 0 ≤ w c)
    (he : ∀ c ∈ cs, 0 < w c → pop (s c) zs % 2 = 0) :
    sep s w cs x y ≤ cost (sep s w cs) m := by
  induction cs with
  | nil => rw [cost_nil, sep]; grind
  | cons c cs ih =>
    rw [cost_cons, sep]
    exact OrderedAdd.add_le_add
      (cut_floor hc (hn c (by simp)) (he c (by simp)))
      (ih (fun k hk => hn k (by simp [hk])) (fun k hk => he k (by simp [hk])))

/-- A distinguished cut containing both endpoints and crossed twice contributes
an extra two copies of its price, in addition to all the separating cuts. -/
theorem cost_two {s : K → V → Bool} {w : K → P} {cs : List K}
    {x y : V} {zs : List V} {m : List (V × V)} {J : K}
    (hc : (ends m).Perm (x::y::zs))
    (hn : ∀ c ∈ cs, 0 ≤ w c)
    (he : ∀ c ∈ cs, 0 < w c → pop (s c) zs % 2 = 0)
    (hJ : J ∈ cs) (hxy : s J x = s J y) (hcnt : 2 ≤ crosses (s J) m) :
    sep s w cs x y + (w J + w J) ≤ cost (sep s w cs) m := by
  induction cs with
  | nil => simp at hJ
  | cons c cs ih =>
    have hn' : ∀ k ∈ cs, 0 ≤ w k := fun k hk => hn k (by simp [hk])
    have he' : ∀ k ∈ cs, 0 < w k → pop (s k) zs % 2 = 0 :=
      fun k hk => he k (by simp [hk])
    rcases List.mem_cons.mp hJ with h|h
    · subst c
      have f := cost_floor hc hn' he'
      have g := copies_two (hn J hJ) hcnt
      rw [cost_cons, sep, if_pos hxy]
      grind
    · have f := ih hn' he' h
      have g := cut_floor (s := s c) hc (hn c (by simp)) (he c (by simp))
      rw [cost_cons, sep]
      grind

theorem cost_dual {Q : V → V → P} {a : V → P} {m : List (V × V)}
    (h : ∀ e ∈ m, Q e.1 e.2 ≤ a e.1 + a e.2) :
    cost Q m ≤ price a (ends m) := by
  induction m with
  | nil => simp only [price, ends, cost, List.map_nil, List.sum_nil]; grind
  | cons e m ih =>
    rcases e with ⟨u,v⟩
    have f : Q u v ≤ a u + a v := h (u,v) (by simp)
    have g := ih (fun e he => h e (by simp [he]))
    rw [ends, cost]
    unfold price at *
    simp only [List.map_cons, List.sum_cons]
    grind

/-- The matching supplied by a nonzero cofactor term is impossible at a
tight entry inside an untouched positive cut. Only positive cuts of the
pivot set need even parity. -/
theorem no_tight_matching {s : K → V → Bool} {w : K → P} {cs : List K}
    {a : V → P} {x y : V} {zs : List V} {m : List (V × V)} {J : K}
    (hc : (ends m).Perm (x::y::zs))
    (hn : ∀ c ∈ cs, 0 ≤ w c)
    (he : ∀ c ∈ cs, 0 < w c → pop (s c) zs % 2 = 0)
    (hJ : J ∈ cs) (hpos : 0 < w J)
    (hx : s J x = true) (hy : s J y = true)
    (hz : ∀ z ∈ zs, s J z = false)
    (hbridge : ∃ z ∈ zs, (x,z) ∈ m ∨ (z,x) ∈ m)
    (hprice : price a zs = 0)
    (hdual : ∀ e ∈ m, sep s w cs e.1 e.2 ≤ a e.1 + a e.2)
    (htight : sep s w cs x y = a x + a y) : False := by
  have hcross : 0 < crosses (s J) m := by
    obtain ⟨z, iz, h|h⟩ := hbridge
    · apply crossed h
      simp [hx, hz z iz]
    · apply crossed h
      simp [hx, hz z iz]
  have hcnt : 2 ≤ crosses (s J) m := by
    have h := crossing_parity (s J) m
    rw [pop_perm _ hc, pop, pop, hx, hy] at h
    have p := he J hJ hpos
    simp only [Bool.toNat_true] at h
    omega
  have lower := cost_two hc hn he hJ (hx.trans hy.symm) hcnt
  have upper := cost_dual hdual
  rw [price_perm a hc] at upper
  unfold price at upper hprice
  simp only [List.map_cons,List.sum_cons,hprice] at upper
  grind


/-- Charge for proper internal cuts containing both x and y, written only
in terms of membership relative to d and t. -/
def joint (s : K → V → Bool) (w : K → P) (d t x y : V) : List K → P
  | [] => 0
  | c::cs =>
    (if s c d = s c t ∧ s c x ≠ s c d ∧ s c y ≠ s c d then w c else 0)
      + joint s w d t x y cs

theorem joint_nonneg {s : K → V → Bool} {w : K → P} {cs : List K}
    {d t x y : V} (hn : ∀ c ∈ cs, 0 ≤ w c) :
    0 ≤ joint s w d t x y cs := by
  induction cs with
  | nil => rw [joint]; grind
  | cons c cs ih =>
    have := ih (fun k hk => hn k (by simp [hk]))
    have := hn c (by simp)
    rw [joint]
    split <;> grind

end Prices

section Identity
variable [IntModule P]

theorem cut_identity (d t x y : Bool) (q : P) (h : d ≠ t → x = t ∧ y = t) :
    (if x = t then 0 else q) + (if d = y then 0 else q) =
    (if d = t then 0 else q) + (if x = y then 0 else q) +
    ((if d = t ∧ x ≠ d ∧ y ≠ d then q else 0) +
     (if d = t ∧ x ≠ d ∧ y ≠ d then q else 0)) := by
  cases d <;> cases t <;> cases x <;> cases y <;> simp_all <;> grind

theorem sep_identity {s : K → V → Bool} {w : K → P} {cs : List K}
    {d t x y : V} (hs : ∀ c ∈ cs, s c d ≠ s c t → s c x = s c t ∧ s c y = s c t) :
    sep s w cs x t + sep s w cs d y =
    sep s w cs d t + sep s w cs x y +
    (joint s w d t x y cs + joint s w d t x y cs) := by
  induction cs with
  | nil => simp only [sep, joint]; grind
  | cons c cs ih =>
    have tt := ih (fun k hk => hs k (by simp [hk]))
    have hh := cut_identity _ _ _ _ (w c) (hs c (by simp))
    simp only [sep, joint]
    grind

/-- The slack at the modified entry is the sum of two slacks and the
nonnegative shared-cut term. The d,t slack is zero by dual feasibility DF3. -/
theorem slack_formula {s : K → V → Bool} {w : K → P} {cs : List K}
    {d t x y : V} {a : V → P}
    (hs : ∀ c ∈ cs, s c d ≠ s c t → s c x = s c t ∧ s c y = s c t)
    (hdt : sep s w cs d t = a d + a t) :
    a x + a y - sep s w cs x y =
    (a x + a t - sep s w cs x t) + (a d + a y - sep s w cs d y) +
    (joint s w d t x y cs + joint s w d t x y cs) := by
  have := sep_identity (w := w) hs
  grind

end Identity


section Matrices
variable {F : Type} [Field F]

/-- Row index d and column index t. The pivot row and pivot column are left
in the array, with zeroed coordinates. Restricting away from them gives the
one-pivot Schur complement. -/
def schur (A : V → V → F) (d t : V) (i j : V) : F :=
  A i j - (A d j / A d t) * A i t

/-- One simultaneous correction. `target` specifies the internal columns other than t.
Transposition gives the case where the bud is a column. -/
def repair (A : V → V → F) (d t : V) (target : V → Bool) (i j : V) : F :=
  if target j then schur A d t i j else A i j

theorem clears {A : V → V → F} {d t y : V} {target : V → Bool}
    (hp : A d t ≠ 0) (hy : target y = true) :
    repair A d t target d y = 0 := by
  rw [repair, if_pos hy, schur, Field.div_eq_mul_inv]
  have hi := Field.mul_inv_cancel hp
  grind

theorem preserves_tip {A : V → V → F} {d t : V} {target : V → Bool}
    (ht : target t = false) (i : V) :
    repair A d t target i t = A i t := by
  simp [repair,ht]

theorem preserves_exterior {A : V → V → F} {d t i : V} {target : V → Bool}
    (hi : A i t = 0) (j : V) :
    repair A d t target i j = A i j := by
  unfold repair schur
  rw [hi]
  split <;> grind

theorem only_changed {A : V → V → F} {d t i j : V} {target : V → Bool}
    (hc : repair A d t target i j ≠ A i j) :
    target j = true ∧ A d j ≠ 0 ∧ A i t ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · cases hj : target j
    · simp [repair,hj] at hc
    · rfl
  · intro hd
    apply hc
    unfold repair schur
    rw [hd, Field.div_eq_mul_inv]
    split <;> grind
  · intro hi
    exact hc (preserves_exterior hi j)

theorem preserves_schur {A : V → V → F} {d t : V} {target : V → Bool}
    (hp : A d t ≠ 0) (ht : target t = false) :
    schur (repair A d t target) d t = schur A d t := by
  funext i j
  rw [schur, preserves_tip ht, preserves_tip ht]
  cases hj : target j
  · simp only [repair, hj, Bool.false_eq_true, ↓reduceIte, schur]
  · rw [clears hp hj, Field.div_eq_mul_inv]
    rw [repair, if_pos hj]
    grind

/-- A fixed elimination map annihilating the old tip column returns exactly
the same values on *all* columns. In particular, if it annihilates the full
dummy block, that remains true when some target columns are dummies. -/
theorem preserves_elimination {A : V → V → F} {d t : V} {target : V → Bool}
    (E : (V → F) → F)
    (hlin : ∀ (u v : V → F) (b : F), E (fun i => u i - b * v i) = E u - b * E v)
    (hzero : E (fun i => A i t) = 0) (j : V) :
    E (fun i => repair A d t target i j) = E (fun i => A i j) := by
  cases h : target j
  · simp [repair, h]
  · simp only [repair, h, ↓reduceIte, schur]
    rw [hlin (fun i => A i j) (fun i => A i t), hzero]
    grind

end Matrices


section Combined
variable {F : Type} [Field F]
variable [IntModule P] [LE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

/-- For every cut separating d and t, each corrected column lies on the tip side,
as does each non-bud row with a nonzero tip entry. These are local membership
conditions supplied by laminarity and the external privacy of t. -/
def Located (A : V → V → F) (s : K → V → Bool) (cs : List K)
    (d t : V) (target : V → Bool) : Prop :=
  ∀ c ∈ cs, s c d ≠ s c t →
    (∀ i, i ≠ d → A i t ≠ 0 → s c i = s c t) ∧
    (∀ j, target j = true → s c j = s c t)

def Feasible (Q : V → V → P) (a : V → P) (A : V → V → F) : Prop :=
  ∀ i j, A i j ≠ 0 → Q i j ≤ a i + a j

/-- A correction never changes any position of zero or negative slack.
The exit perturbation provides *disequality*, not a sign. The sign follows
from feasibility and a nonzero d,j entry. -/
theorem changes_strictly_slack {s : K → V → Bool} {w : K → P} {cs : List K}
    {a : V → P} {A : V → V → F} {d t : V} {target : V → Bool}
    (hn : ∀ c ∈ cs, 0 ≤ w c)
    (hdf : Feasible (sep s w cs) a A)
    (hdt : sep s w cs d t = a d + a t)
    (hsep : Located A s cs d t target)
    (hexit : ∀ y, target y = true → A d y ≠ 0 → sep s w cs d y ≠ a d + a y)
    {i j : V} (h : repair A d t target i j ≠ A i j) :
    sep s w cs i j < a i + a j := by
  obtain ⟨hj,hdj,hit⟩ := only_changed h
  have hj' : sep s w cs d j < a d + a j := by
    have := hdf d j hdj
    have := hexit j hj hdj
    grind
  by_cases hi : i = d
  · subst i; exact hj'
  have hl : ∀ c ∈ cs, s c d ≠ s c t → s c i = s c t ∧ s c j = s c t := by
    intro c mc hct
    obtain ⟨f,g⟩ := hsep c mc hct
    exact ⟨f i hi hit, g j hj⟩
  have := slack_formula hl hdt
  have := hdf i t hit
  have : 0 ≤ joint s w d t i j cs := joint_nonneg hn
  grind

/-- Local normalization package. `V` can be the disjoint union of the row
and column indices, with the rectangular matrix extended by zero. -/
theorem normalize {s : K → V → Bool} {w : K → P} {cs : List K}
    {a : V → P} {A : V → V → F} {d t : V} {target : V → Bool}
    (hp : A d t ≠ 0) (ht : target t = false)
    (hn : ∀ c ∈ cs, 0 ≤ w c)
    (hdf : Feasible (sep s w cs) a A)
    (hdt : sep s w cs d t = a d + a t)
    (hsep : Located A s cs d t target)
    (hexit : ∀ y, target y = true → A d y ≠ 0 → sep s w cs d y ≠ a d + a y) :
    let B := repair A d t target
    (∀ i, B i t = A i t) ∧ (∀ j, target j = true → B d j = 0) ∧
    (∀ i, A i t = 0 → ∀ j, B i j = A i j) ∧
    schur B d t = schur A d t ∧ Feasible (sep s w cs) a B ∧
    (∀ i j, sep s w cs i j = a i + a j → B i j = A i j) := by
  refine ⟨preserves_tip ht, fun _ h => clears hp h, fun _ h => preserves_exterior h,
    preserves_schur hp ht, ?_, ?_⟩
  · intro i j h
    by_cases hc : repair A d t target i j = A i j
    · exact hdf i j (hc ▸ h)
    · have := changes_strictly_slack hn hdf hdt hsep hexit hc
      grind
  · intro i j eq
    by_cases hc : repair A d t target i j = A i j
    · exact hc
    · have := changes_strictly_slack hn hdf hdt hsep hexit hc
      grind

end Combined

#print axioms pop_perm
#print axioms crossing_parity
#print axioms crossed
#print axioms price_perm
#print axioms cost_nil
#print axioms cost_cons
#print axioms copies_nonneg
#print axioms copies_two
#print axioms cut_floor
#print axioms cost_floor
#print axioms cost_two
#print axioms cost_dual
#print axioms no_tight_matching
#print axioms joint_nonneg
#print axioms cut_identity
#print axioms sep_identity
#print axioms slack_formula
#print axioms clears
#print axioms preserves_tip
#print axioms preserves_exterior
#print axioms only_changed
#print axioms preserves_schur
#print axioms preserves_elimination
#print axioms changes_strictly_slack
#print axioms normalize
end ParityBud
