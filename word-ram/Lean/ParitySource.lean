import Std

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
# Transporting a source-blossom witness across an augmentation

The first theorem works with the original-line projection in a fixed source
blossom. Each vertex has a line and a Boolean side. On the source line, true
is the endpoint on the augmenting path. The other endpoints need no preferred
order. The closed walk W comes from the two branches at the birth of the
smallest source blossom. We assume only its membership properties here.

The second part covers all vertices, including dummies. It proves equality of
the signed vertex price and the odd-cut sum after the pivot. Nonsingularity,
route construction, and uniqueness of matchings are separate obligations.
-/
namespace ParitySource
open Lean.Grind

variable {V : Type}

/-- Symmetric difference, implemented by pointwise XOR. -/
def diff (Y D : V → Bool) (x : V) := Y x ^^ D x

section Originals
variable {I : Type} [DecidableEq I]

abbrev Endpt (I : Type) := I × Bool

def other (v : Endpt I) : Endpt I := (v.1,!v.2)

def full (S : Endpt I → Bool) (i : I) := S (i,true) = S (i,false)

/-- Membership assumptions before the pivot on original vertices of H.
D is the path, R gives the old routes, W contains both original source ends. -/
structure LocalData (s : I) (D W : Endpt I → Bool)
    (R : Endpt I → Endpt I → Bool) : Prop where
  path_root : ∀ b, D (s,b) = b
  path_line : ∀ i, i ≠ s → full D i
  closed_root : ∀ b, W (s,b) = true
  closed_line : ∀ i, i ≠ s → full W i
  route_end : ∀ v, R v v = true
  route_line : ∀ v i, i ≠ s → full (R v) i
  route_root : ∀ v, R v (s,true) ≠ R v (s,false)

def anchor (D : Endpt I → Bool) (v : Endpt I) :=
  if D v then other v else v

def standard (D : Endpt I → Bool) (R : Endpt I → Endpt I → Bool)
    (v x : Endpt I) : Bool :=
  if x = anchor D v then false else R (anchor D v) x

def corrected (s : I) (D W : Endpt I → Bool)
    (R : Endpt I → Endpt I → Bool) (v : Endpt I) : Endpt I → Bool :=
  if v = (s,true) then W else standard D R v

variable {s : I} {D W : Endpt I → Bool} {R : Endpt I → Endpt I → Bool}

/-- In the unmodified formula, X wrongly contains the chosen source end. -/
theorem standard_hits_chosen (h : LocalData s D W R) :
    diff (standard D R (s,true)) D (s,true) = true := by
  have e := h.route_end (s,false)
  have r := h.route_root (s,false)
  simp [diff, standard, anchor, other, h.path_root]
  grind

omit [DecidableEq I] in
theorem full_both (S : Endpt I → Bool) (i : I) (b : Bool) (e : full S i) :
    S (i,!b) = S (i,b) := by
  cases b
  · exact e
  · exact e.symm

theorem corrected_end (h : LocalData s D W R) (v : Endpt I) :
    diff (corrected s D W R v) D v = false ∧
    diff (corrected s D W R v) D (other v) = true := by
  rcases v with ⟨i,b⟩
  by_cases hi : i = s
  · subst i
    cases b
    · have e := h.route_end (s,false)
      have r := h.route_root (s,false)
      simp [diff, corrected, standard, anchor, other, h.path_root]
      grind
    · simp [diff, corrected, other, h.path_root, h.closed_root]
  · have p := full_both D i b (h.path_line i hi)
    have n : b ≠ !b := by cases b <;> decide
    cases q : D (i,b)
    · have r := full_both (R (i,b)) i b (h.route_line _ i hi)
      rw [h.route_end] at r
      simp [diff, corrected, standard, anchor, other, hi, q, p, r, Ne.symm n]
    · have r := full_both (R (i,!b)) i b (h.route_line _ i hi)
      rw [h.route_end] at r
      simp [diff, corrected, standard, anchor, other, hi, q, p, r.symm, n]

theorem corrected_elsewhere (h : LocalData s D W R) (v : Endpt I)
    (j : I) (hj : j ≠ v.1) : full (diff (corrected s D W R v) D) j := by
  have ha : (anchor D v).1 = v.1 := by
    unfold anchor
    split <;> rfl
  have hn : ∀ b : Bool, (j,b) ≠ anchor D v :=
    fun b e => hj ((congrArg Prod.fst e).trans ha)
  by_cases hv : v = (s,true)
  · subst v
    have f : j ≠ s := hj
    have p := h.path_line j f
    have w := h.closed_line j f
    unfold full at p w
    simp [full, diff, corrected, w, p]
  by_cases hs : j = s
  · subst j
    have r := h.route_root (anchor D v)
    simp [full, diff, corrected, hv, standard, hn, h.path_root]
    cases e : R (anchor D v) (s,false) <;> simp [e] at r ⊢ <;> exact r
  · have p := h.path_line j hs
    have r := h.route_line (anchor D v) j hs
    unfold full at p r
    simp [full, diff, corrected, hv, standard, hn, p, r]

/-- X omits v, contains its mate, and on every other line contains both
endpoints or neither. This includes the two cases v=s and v=mate(s). -/
theorem corrected_pairs (h : LocalData s D W R) (v : Endpt I) :
    let X := diff (corrected s D W R v) D
    X v = false ∧ X (other v) = true ∧ ∀ j, j ≠ v.1 → full X j := by
  exact ⟨(corrected_end h v).1, (corrected_end h v).2, corrected_elsewhere h v⟩
/-- Assemble Y from a witness U inside H and the complement of H in D. -/
def assembled (H U D : V → Bool) (x : V) := if H x then U x else D x

theorem outside_cancel (H U D : V → Bool) (x : V) (hx : H x = false) :
    diff (assembled H U D) D x = false := by
  simp [diff, assembled, hx]

/-- Lift the original-line calculation to the vertex set with dummy pairs.
The embedding `orig` lists the two original vertices on each line in H.
All such vertices are inside H. Added unused dummy pairs do not change U
on this image. -/
theorem transferred_pairs (h : LocalData s D W R) (v : Endpt I)
    (orig : Endpt I → V) (H U pivot : V → Bool)
    (inside : ∀ x, H (orig x) = true)
    (path : ∀ x, pivot (orig x) = D x)
    (data : ∀ x, U (orig x) = corrected s D W R v x) :
    let X := diff (assembled H U pivot) pivot
    X (orig v) = false ∧ X (orig (other v)) = true ∧
      (∀ j, j ≠ v.1 → full (X ∘ orig) j) ∧
      (∀ x, H x = false → X x = false) := by
  have e : (diff (assembled H U pivot) pivot) ∘ orig =
      diff (corrected s D W R v) D := by
    funext x
    simp [Function.comp, diff, assembled, inside, path, data]
  obtain ⟨h₁,h₂,h₃⟩ := corrected_pairs h v
  rw [← e] at h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃,outside_cancel H U pivot⟩
end Originals

section Transport
variable {K P : Type}

def countCut (c S : V → Bool) : List V → Nat
  | [] => 0
  | x::xs => (c x && S x).toNat + countCut c S xs

theorem parity_diff (c Y D : V → Bool) (xs : List V) :
    countCut c (diff Y D) xs % 2 =
      (countCut c Y xs + countCut c D xs) % 2 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hc : c x <;> cases hy : Y x <;> cases hd : D x <;>
      simp only [countCut, diff, hc, hy, hd] <;>
      simp <;> omega

variable [IntModule P]

def signedPrice (a : V → P) (S : V → Bool) : List V → P
  | [] => 0
  | x::xs => (if S x then a x else 0) + signedPrice a S xs

def flip (a : V → P) (D : V → Bool) (x : V) :=
  if D x then -a x else a x

theorem signed_diff (a : V → P) (Y D : V → Bool) (xs : List V) :
    signedPrice (flip a D) (diff Y D) xs = signedPrice a Y xs - signedPrice a D xs := by
  induction xs with
  | nil => simp [signedPrice]; grind
  | cons x xs ih =>
    simp only [signedPrice, ih]
    cases hy : Y x <;> cases hd : D x <;>
      simp [flip, diff, hy, hd] <;> grind

def oddCost (c : K → V → Bool) (w : K → P) (xs : List V) (S : V → Bool) :
    List K → P
  | [] => 0
  | k::ks =>
    (if countCut (c k) S xs % 2 = 1 then w k else 0) + oddCost c w xs S ks

theorem cost_diff (c : K → V → Bool) (w : K → P) (xs : List V)
    (Y D : V → Bool) (ks : List K)
    (even : ∀ k ∈ ks, w k ≠ 0 → countCut (c k) D xs % 2 = 0) :
    oddCost c w xs (diff Y D) ks = oddCost c w xs Y ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [oddCost, oddCost, ih (fun i hi => even i (List.mem_cons_of_mem _ hi))]
    by_cases h : w k = 0
    · simp [h]
    have e := even k (by simp) h
    have t := parity_diff (c k) Y D xs
    have u : countCut (c k) (diff Y D) xs % 2 = countCut (c k) Y xs % 2 := by omega
    rw [u]

/-- D represents the pivot P*. All its nonzero-price cuts have even
intersection and its signed price is zero. Equality for Y transfers to X. -/
theorem witness_price (a : V → P) (c : K → V → Bool) (w : K → P)
    (xs : List V) (ks : List K) (Y D : V → Bool)
    (even : ∀ k ∈ ks, w k ≠ 0 → countCut (c k) D xs % 2 = 0)
    (zero : signedPrice a D xs = 0)
    (tight : signedPrice a Y xs = oddCost c w xs Y ks) :
    signedPrice (flip a D) (diff Y D) xs = oddCost c w xs (diff Y D) ks := by
  rw [signed_diff, zero, tight, cost_diff c w xs Y D ks even]
  grind
end Transport

#print axioms standard_hits_chosen
#print axioms full_both
#print axioms corrected_end
#print axioms corrected_elsewhere
#print axioms corrected_pairs
#print axioms outside_cancel
#print axioms transferred_pairs
#print axioms parity_diff
#print axioms signed_diff
#print axioms cost_diff
#print axioms witness_price
end ParitySource
