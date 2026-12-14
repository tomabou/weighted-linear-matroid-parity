import ParityPad
import ParityInstall
import FiveGraft
import ParityInsert
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Single-port initialization and zero-column invariance.
These local lemmas use the concrete operations and basis/representation
predicates of v0.3. They do not postulate or prove a complete solver.
-/
namespace SinglePortStart
open Lean.Grind ParityCode ParityBridge ParityBud ParityProjection

section Start
variable {P F : Type} (u : Input F P)

def root (i : Nat) := u.n + u.m + 2 * i
def roots := (List.range u.m).map (root u)
theorem distinct : (roots u).Nodup := by
  unfold roots List.Nodup
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp _ List.nodup_range
  intro a b hab
  unfold root
  omega

variable [Field F]

def augmented (i j : Nat) : F :=
  if j < u.n + u.m then ParityPad.matrix u i j else if root u i = j then 1 else 0

theorem passive (i j : Nat) : augmented u i (root u j + 1) = 0 := by
  unfold augmented root
  rw [if_neg (by omega), if_neg (by omega)]

theorem initBasis : Basis (augmented u) (List.range u.m) (roots u) := by
  refine ⟨by simp [roots], distinct u, ?_⟩
  intro b hb x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  have e := hb i hi
  unfold mv at e
  rw [congr_lin (g := fun y => (if root u i = y then (1:F) else 0) * b y) _ ?_] at e
  · rw [ParityCheck.pick (roots u) b _ hx (distinct u)] at e
    exact e
  · intro y hy
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
    unfold augmented root
    rw [if_neg (by omega)]

theorem excludesZero {xs : List Nat} (h : independent (augmented u) (List.range u.m) xs)
    (j : Nat) : root u j + 1 ∉ xs := by
  intro hx
  have bad := h (fun y => if y = root u j + 1 then 1 else 0) ?_ _ hx
  · simp only at bad
    grind
  · intro i _
    apply zero_lin
    intro x _
    dsimp only
    split
    · subst x
      rw [passive]
      grind
    · grind

open ParityLayout ParityPad

def ordinary := u.G ++ extra u
def units := (List.range u.m).map (fun i => (root u i, root u i + 1))

omit [Field F] in
theorem ordinaryLabels (even : u.m % 2 = 0) :
    ends (ordinary u) = List.range (u.n + u.m) := by
  rw [ordinary, ends_append, given, auxiliary u even, List.range_eq_range',
    List.range_eq_range']
  simpa only [Nat.zero_add] using List.range'_append_1 (s := 0) (m := u.n) (n := u.m)

omit [Field F] in
theorem apart (even : u.m % 2 = 0) : ∀ e ∈ ordinary u, e ∉ units u := by
  intro e he hu
  have low := ParityNo.fst_mem_ends _ _ he
  rw [ordinaryLabels _ even] at low
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
  change root u i ∈ List.range (u.n + u.m) at low
  rw [List.mem_range, root] at low
  omega

theorem retains (even : u.m % 2 = 0) {xs : List Nat} (sub : xs ⊆ ends (ordinary u)) :
    Basis (augmented u) u.rows xs ↔ Basis (matrix u) u.rows xs := by
  have eq (b : Nat → F) (i : Nat) : mv (augmented u) xs b i = mv (matrix u) xs b i := by
    apply congr_lin
    intro j hj
    have hj' := sub hj
    rw [ordinaryLabels _ even, List.mem_range] at hj'
    rw [augmented, if_pos hj']
  unfold Basis independent
  simp only [eq]

theorem penaltyBasis (even : u.m % 2 = 0) : Basis (augmented u) u.rows (ends (extra u)) := by
  apply (retains u even ?_).mpr (padded u even)
  rw [ordinary, ends_append]
  exact fun _ hm => List.mem_append_right _ hm

theorem excludesPair {xs : Pairs Nat} (h : Basis (augmented u) u.rows (ends xs)) :
    ∀ e ∈ xs, e ∉ units u := by
  intro e he hu
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem he
  apply excludesZero u h.2.2 j
  rw [ends_append]
  exact List.mem_append_right _ (by simp [ends])

/-- Initial table at a live root row. On row names outside the roots,
    define all coordinates to be zero. -/
def init (x y : Nat) : F :=
  if u.n + u.m ≤ x ∧ x < u.n + 3*u.m ∧ (x - (u.n + u.m)) % 2 = 0
  then augmented u ((x - (u.n + u.m))/2) y else 0

theorem initAt (i y : Nat) (hi : i < u.m) : init u (root u i) y = augmented u i y := by
  unfold init root
  rw [if_pos (by omega)]
  congr 1
  omega

theorem initRep (N : List Nat) :
    Represents (augmented u) u.rows (roots u) N [] [] (init u) (fun _ _ => 0) := by
  constructor
  · intro c _ y hy
    contradiction
  · intro x hx
    contradiction
  · intro i hi y _
    have hi' := List.mem_range.mp hi
    unfold mv
    let b := fun x => sch (init u) (fun _ _ => 0) [] x y
    rw [congr_lin (g := fun x => (if root u i = x then (1:F) else 0) * b x) _ ?_]
    · have mem : root u i ∈ roots u := List.mem_map.mpr ⟨i,hi,rfl⟩
      rw [ParityCheck.pick (roots u) b _ mem (distinct u)]
      simp only [b, sch, mv, lin, List.map_nil, List.sum_nil, initAt u i y hi']
      grind
    · intro x hx
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
      unfold augmented root
      rw [if_neg (by omega)]

open ParityPenalty ParityTerminal

variable [IntModule P] [LE P] [DecidableLE P] (sc : Scalars P)
def height := radius u.G u.w + sc.unitW
def cost := extend (extra u) u.w (penalty u sc)
def fullCost := extend (units u) (cost u sc) (-(height u sc + height u sc))

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

omit [Field F] in
theorem initialSlack (e : Nat × Nat) (he : e ∈ ordinary u) :
    0 < height u sc + sc.half (cost u sc e) := by
  have hs := nonneg (magnitude ∘ u.w) (fun e => (mag (u.w e)).1) u.G
  change 0 ≤ radius u.G u.w at hs
  have hm := sc.positive
  have halves := sc.halves (cost u sc e)
  unfold height
  rcases List.mem_append.mp he with h | h
  · obtain ⟨pre,post,eq⟩ := List.append_of_mem h
    have b := nonneg (magnitude ∘ u.w) (fun e => (mag (u.w e)).1) pre
    have c := nonneg (magnitude ∘ u.w) (fun e => (mag (u.w e)).1) post
    have nonnegE := (mag (u.w e)).1
    have d := (mag (u.w e)).2.2
    have eqCost : cost u sc e = u.w e := if_neg (disjoint u e h)
    rw [eqCost] at halves ⊢
    unfold radius
    rw [eq, ParityOptimal.price_append]
    change 0 < price (magnitude ∘ u.w) pre +
      (magnitude (u.w e) + price (magnitude ∘ u.w) post) + sc.unitW + sc.half (u.w e)
    grind
  · have eqCost : cost u sc e = penalty u sc := if_pos h
    rw [eqCost] at halves ⊢
    unfold penalty at halves ⊢
    grind

omit [Field F] in
theorem lower (even : u.m % 2 = 0) {e f : Nat × Nat}
    (he : e ∈ units u) (hf : f ∈ ordinary u) :
    fullCost u sc e < fullCost u sc f := by
  have h := initialSlack u sc f hf
  have d := sc.halves (cost u sc f)
  unfold fullCost extend
  rw [if_pos he, if_neg (apart u even f hf)]
  grind

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem project (even : u.m % 2 = 0) {B : Pairs Nat}
    (opt : Minimum (augmented u) u.rows (ordinary u ++ units u) (fullCost u sc) B) :
    Minimum (matrix u) u.rows (ordinary u) (cost u sc) B := by
  have ex := excludesPair u opt.2.1
  obtain ⟨N, hN⟩ := opt.1
  have part := hN.filter (fun e => decide (e ∉ units u))
  have keep := List.filter_eq_self.mpr (fun e he => decide_eq_true (apart u even e he))
  have keepB := List.filter_eq_self.mpr (fun e he => decide_eq_true (ex e he))
  have drop := List.filter_eq_nil_iff.mpr
    (show ∀ e ∈ units u, ¬ decide (e ∉ units u) = true from fun e he => by simp [he])
  rw [List.filter_append, List.filter_append, keep, keepB, drop, List.append_nil] at part
  have sub : ends B ⊆ ends (ordinary u) := by
    intro x hx
    apply (ends_perm part).symm.subset
    rw [ends_append]
    exact List.mem_append_left _ hx
  refine ⟨⟨_,part⟩, (retains u even sub).mp opt.2.1, ?_⟩
  intro use h
  have rhs := opt.2.2 (fun e => if e ∈ units u then false else use e)
  rw [ParityNo.extend_selection _ _ (apart u even)] at rhs
  have bound := rhs ((retains u even (ends_sub List.filter_sublist).subset).mpr h)
  have priceEq (X : Pairs Nat) (hx : ∀ e ∈ X, e ∉ units u) :
      price (fullCost u sc) X = price (cost u sc) X := by
    have same : ∀ e ∈ X, fullCost u sc e = cost u sc e := fun e he => if_neg (hx e he)
    unfold price
    rw [List.map_congr_left same]
  rw [priceEq B ex, priceEq _ (fun e he => apart u even e (List.mem_filter.mp he).1)] at bound
  exact bound

theorem finish (even : u.m % 2 = 0) {B : Pairs Nat}
    (opt : Minimum (augmented u) u.rows (ordinary u ++ units u) (fullCost u sc) B) :
    u.right (decode u.G (extra u) u.w (penalty u sc) B) := by
  apply ParityPad.original
  rcases decoded_minimum _ _ _ _ _ _ _ (disjoint u) (high u sc) (project u sc even opt)
    with ⟨hd,h⟩ | ⟨hd,h⟩
  · rw [hd]; exact h
  · rw [hd]; exact h

end Start

section Invariant
variable {V F R : Type} [Field F] {M : V → V → F} {z : V}

/-- In all rows, not merely the original rows after elimination. -/
def Dark (C : V → V → F) (y : V) := ∀ i, C i y = 0

theorem initialDark {P : Type} (u : Input F P) (j : Nat) :
    Dark (init u) (root u j + 1) := by
  intro x
  unfold init
  split
  · exact passive _ _ _
  · rfl

/-- A solution of the pivot-block system for the passive column is zero;
    in particular both parts of a principal exchange retain this column. -/
theorem Dark.block (h : Dark M z) {D E : List V} {K : V → V → F}
    (pivot : ParityRank.Free M D E)
    (sol : ∀ i ∈ D, mv M E (fun y => K y z) i = M i z) :
    (∀ y ∈ E, K y z = 0) ∧ Dark (sch M K E) z := by
  have zero : ∀ y ∈ E, K y z = 0 :=
    pivot (fun y => K y z) (fun i hi => (sol i hi).trans (h i))
  refine ⟨zero, fun i => ?_⟩
  have v : mv M E (fun y => K y z) i = 0 := by
    apply zero_lin
    intro y hy
    dsimp only
    rw [zero _ hy]
    grind
  rw [sch, h i, v]
  grind

theorem Dark.repairCol (h : Dark M z) (d t : V) (mask : V → Bool) :
    Dark (repair M d t mask) z := by
  intro i
  simp only [repair, schur, h i, h d, Field.div_eq_mul_inv]
  split <;> grind

theorem Dark.repairRow (h : Dark M z) (d t : V) (mask : V → Bool) :
    Dark (turn (repair (turn M) d t mask)) z := by
  intro i
  simp only [turn, repair, schur, h i, h t]
  split <;> grind

theorem restrictRepresentation {A : R → V → F} {rs : List R} {B N N' D E : List V}
    {K : V → V → F} (h : Represents A rs B N D E M K) (sub : N' ⊆ N) :
    Represents A rs B N' D E M K :=
  ⟨h.pivot, fun x hx y hy => h.solve x hx y (sub hy),
   fun i hi y hy => h.real i hi y (sub hy)⟩

variable [DecidableEq V]

theorem Dark.pivot (h : Dark M z) {x y : V} (hp : M x y ≠ 0) :
    Dark (FiveGraft.pivot M x y) z := by
  have ne : z ≠ y := by
    intro E
    subst y
    exact hp (h x)
  intro i
  simp only [FiveGraft.pivot, if_neg ne, schur, h i, h x, Field.div_eq_mul_inv]
  split <;> grind

theorem Dark.graftCol (h : Dark M z) {p : FiveGraft.Block V} (hp : FiveGraft.BT2 M p) :
    Dark (FiveGraft.column M p) z := by
  rw [FiveGraft.column_eq hp]
  exact h.repairCol _ _ _

theorem Dark.graftRow (h : Dark M z) {p : FiveGraft.Block V}
    (hp : FiveGraft.BT2 (turn M) p) : Dark (FiveGraft.row M p) z := by
  rw [FiveGraft.row_eq hp]
  exact h.repairRow _ _ _

open ParityPeelPass
theorem Dark.peel (h : Dark M z) {p : Gate V} (hp : Pivot M p) : Dark (fix M p) z := by
  intro i
  rw [value_fix hp, h i, h p.row, Field.div_eq_mul_inv]
  split <;> grind

theorem Dark.peels (h : Dark M z) {ps : List (Gate V)} (hp : legal M ps) :
    Dark (run M ps) z := by
  induction ps generalizing M with
  | nil => exact h
  | cons p ps ih =>
    rw [legal] at hp
    rw [run]
    exact ih (h.peel hp.1) hp.2

open ParityInsert
theorem Dark.wrap (h : Dark M z) (row : Bool) (H mask : V → Bool)
    (r g t d : V) (fresh : z ≠ d) :
    Dark (create row H mask M r g t d) z := by
  intro i
  cases row <;> simp [create, border, external, alpha, turn, fresh, h i, h r, h g,
                       Field.div_eq_mul_inv] <;> grind

open ParityInstall
theorem Dark.copy (h : Dark M z) (a : Tags V) (m : V → V) (p : Gate V)
    (fresh : z ≠ p.row) : Dark (write a m M p) z := by
  intro i
  simp [write, fresh, h i, h (a.src p.row)]

theorem Dark.copies (h : Dark M z) (a : Tags V) (m : V → V) {ps : List (Gate V)}
    (fresh : ∀ p ∈ ps, z ≠ p.row) : Dark (build a m M ps) z := by
  induction ps generalizing M with
  | nil => exact h
  | cons p ps ih =>
    exact ih (h.copy a m p (fresh p (by simp))) (fun q hq => fresh q (by simp [hq]))

end Invariant
#print axioms initBasis
#print axioms initRep
#print axioms initialDark
#print axioms penaltyBasis
#print axioms lower
#print axioms initialSlack
#print axioms excludesPair
#print axioms restrictRepresentation
#print axioms Dark.block
#print axioms Dark.pivot
#print axioms Dark.graftRow
#print axioms Dark.graftCol
#print axioms Dark.peels
#print axioms Dark.copies
#print axioms Dark.wrap
#print axioms finish

end SinglePortStart
