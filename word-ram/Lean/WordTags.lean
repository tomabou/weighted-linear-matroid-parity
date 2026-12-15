import ForestSidon
import WordGram

/-!
The main price is checked first. This file treats the auxiliary coordinates
when main prices tie. Integers below describe twice the stored price. Thus
V_i has auxiliary component 2e_i and an ordinary signed whole line
contributes ±4 to the corresponding doubled price.
-/
namespace WordTags
open WordGram

variable {X K D B : Type}

/-- Invoke the actual search-forest Sidon lemma using a four-term Gram query.
The common clock can have either sign and can vary between invocations. -/
theorem pair_unique (m : ForestSidon.Model X K D) (o : D → Int) (v : X → D → Int)
    (rep : ∀ x i, v x i = o i + 2 * m.digit x i)
    (cells : B → List D) (bs : List B) (cover : ∀ i, i ∈ bs.flatMap cells)
    (G : B → X → X → Int) (valid : ∀ b ∈ bs, G b = gram v (cells b))
    (x y u w : X) (xy : m.unit x ≠ m.unit y) (uw : m.unit u ≠ m.unit w)
    (tie : (scan v cells G [(x,1),(y,1),(u,-1),(w,-1)] bs).1 = .eq) :
    x = u ∧ y = w ∨ x = w ∧ y = u := by
  rw [scan_correct _ _ _ _ _ valid, lexSign_eq] at tie
  apply ForestSidon.sidon m xy uw
  intro i
  have e := tie i (cover i)
  simp only [combination, rep] at e
  omega

/-- In a marked arm the doubled sum of the two endpoint heights
contains the signed whole-line vector. Read its support in list order. -/
def decode (v : X → D → Int) (i j : X) (ds : List D) : List D :=
  ds.filter (fun d => decide (v i d + v j d ≠ 0))

theorem exact_support (v : X → D → Int) (i j : X) (ds : List D)
    (selected : D → Bool) (sgn : D → Int)
    (nonzero : ∀ d ∈ ds, sgn d ≠ 0)
    (rep : ∀ d ∈ ds, v i d + v j d = if selected d then 4 * sgn d else 0) :
    decode v i j ds = ds.filter selected := by
  apply List.filter_congr
  intro d hd
  rw [rep d hd]
  have nz := nonzero d hd
  cases selected d <;> simp [nz]

theorem nonvanishing (f : D → Int) (ds : List D)
    (selected : D → Bool) (sgn : D → Int)
    (nonzero : ∀ d ∈ ds, sgn d ≠ 0)
    (rep : ∀ d ∈ ds, f d = if selected d then 4 * sgn d else 0)
    (hit : ∃ d ∈ ds, selected d = true) : lexSign f ds ≠ .eq := by
  rintro h
  obtain ⟨d,hd,e⟩ := hit
  have a := lexSign_eq f ds |>.mp h d hd
  rw [rep d hd, e] at a
  have nz := nonzero d hd
  simp at a
  omega

/-- The high line strictly dominates the four lower lines in the
first bid comparison. The order is decreasing in the line index. -/
def unitTag (k i : Nat) : Int := if k = i then 2 else 0

theorem four_lower (a b c d k : Nat) (ha : a < k) (hb : b < k)
    (hc : c < k) (hd : d < k) (hi lo : List Nat) (high : ∀ i ∈ hi, k < i) :
    lexSign (fun i => unitTag k i - unitTag a i - unitTag b i -
      unitTag c i - unitTag d i) (hi ++ k :: lo) = .gt := by
  induction hi with
  | nil =>
    simp [lexSign, unitTag, Nat.ne_of_lt ha, Nat.ne_of_lt hb, Nat.ne_of_lt hc, Nat.ne_of_lt hd]
  | cons i hi ih =>
    obtain ⟨h,t⟩ := List.forall_mem_cons.mp high
    rw [List.cons_append, lexSign]
    have zero : unitTag k i - unitTag a i - unitTag b i - unitTag c i - unitTag d i = 0 := by
      simp [unitTag, Nat.ne_of_lt h, Nat.ne_of_lt (Nat.lt_trans ha h),
        Nat.ne_of_lt (Nat.lt_trans hb h), Nat.ne_of_lt (Nat.lt_trans hc h),
        Nat.ne_of_lt (Nat.lt_trans hd h)]
    rw [ite_eq_left zero]
    exact ih t

/-- In twice-price units the sender offset is even. Taking a
plus-plus deadline on this lattice does not lose a bit of precision. -/
theorem plus_plus (x y clock sx sy : Int)
    (hx : x = 2 * sx - clock) (hy : y = 2 * sy - clock) :
    ∃ delta : Int, x + y = 2 * delta ∧ clock + delta = sx + sy := by
  exact ⟨sx + sy - clock, by omega, by omega⟩

/-- A new slope can be installed without replaying any previous ticks. -/
theorem rate_change (p oldRate newRate t delta : Int) :
    (p + (oldRate - newRate)*t) + newRate*(t+delta) =
      (p + oldRate*t) + newRate*delta := by
  rw [Int.sub_mul, Int.mul_add]
  omega

#print axioms pair_unique
#print axioms exact_support
#print axioms nonvanishing
#print axioms four_lower
#print axioms plus_plus
#print axioms rate_change

/-- Whole-line reconstruction, derived from an actual sum of independent
tags. A line occurs at most once. No digit bound on other prices is needed. -/
def signedFee (sgn : Nat → Int) : List Nat → Nat → Int
  | [], _ => 0
  | i :: is, d => (if i = d then 4 * sgn i else 0) + signedFee sgn is d

theorem fee_coord (s : Nat → Int) (is : List Nat) (nd : is.Nodup) (d : Nat) :
    signedFee s is d = if d ∈ is then 4 * s d else 0 := by
  induction is with
  | nil => simp [signedFee]
  | cons i is ih =>
    obtain ⟨out, distinct⟩ := List.nodup_cons.mp nd
    by_cases h : i = d
    · subst i
      simp [signedFee, ih distinct, out]
    · simp [signedFee, ih distinct, h, Ne.symm h]

theorem parsed (s : Nat → Int) (is : List Nat) (nd : is.Nodup)
    (nz : ∀ d, s d ≠ 0) (n : Nat) (v : X → Nat → Int) (i j : X)
    (fee : ∀ d, v i d + v j d = signedFee s is d) :
    decode v i j (List.range n).reverse =
      ((List.range n).filter (fun d => decide (d ∈ is))).reverse := by
  rw [← List.filter_reverse]
  apply exact_support _ _ _ _ _ s (fun d _ => nz d)
  intro d _
  simp [fee, fee_coord s is nd]

#print axioms parsed

/-- Conditional bridge to numerical radix 32. The bound is required on
the *difference*, after clearing any common denominator. -/
def horner32 (f : D → Int) (a : Int) : List D → Int
  | [] => a
  | d :: ds => horner32 f (32*a + f d) ds

def small32 (f : D → Int) (ds : List D) : Prop :=
  ∀ d ∈ ds, -31 ≤ f d ∧ f d ≤ 31

def sign32 (a : Int) : Ordering := if a = 0 then .eq else if a < 0 then .lt else .gt

theorem leading (f : D → Int) (ds : List D) (small : small32 f ds)
    (a : Int) (nz : a ≠ 0) : sign32 (horner32 f a ds) = sign32 a := by
  induction ds generalizing a with
  | nil => rfl
  | cons d ds ih =>
    have h := small d List.mem_cons_self
    have tail : small32 f ds := fun i hi => small i (List.mem_cons_of_mem _ hi)
    rw [horner32, ih tail _ (by omega)]
    unfold sign32
    split <;> first | omega | (split <;> split <;> first | rfl | omega)

theorem radix_agrees (f : D → Int) (ds : List D) (small : small32 f ds) :
    lexSign f ds = sign32 (horner32 f 0 ds) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have tail : small32 f ds := fun i hi => small i (List.mem_cons_of_mem _ hi)
    rw [lexSign, horner32, Int.mul_zero, Int.zero_add]
    by_cases h : f d = 0
    · rw [ite_eq_left h, h, ih tail]
    rw [ite_eq_right h, leading _ _ tail _ h, sign32, ite_eq_right h]

theorem scan_radix (v : X → D → Int) (cells : B → List D)
    (G : B → X → X → Int) (xs : Terms X) (bs : List B)
    (valid : ∀ b ∈ bs, G b = gram v (cells b))
    (small : small32 (combination v xs) (bs.flatMap cells)) :
    (scan v cells G xs bs).1 =
      sign32 (horner32 (combination v xs) 0 (bs.flatMap cells)) := by
  rw [scan_correct _ _ _ _ _ valid, radix_agrees _ _ small]

#print axioms scan_radix
end WordTags
