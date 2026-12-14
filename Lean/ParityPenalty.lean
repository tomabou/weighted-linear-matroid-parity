import ParityNo
import ParityEnumerate

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
# One certified optimization for both outcomes, including negative weights
Let S be the sum of absolute values of the original weights. The new pairs
cost H > S+S. No Archimedean hypothesis or multiplication of weights is used.
-/
namespace ParityPenalty
open Lean.Grind ParityBud ParityNo ParityLayout ParityBridge ParityCheck ParityTerminal
open ParityOptimal ParityEnumerate

variable {V P F R J : Type} [IntModule P] [LE P] [DecidableLE P]

def magnitude (p : P) := if 0 ≤ p then p else -p
def radius (G : Pairs V) (w : V × V → P) := price (magnitude ∘ w) G

variable [DecidableEq V]
def extend (U : Pairs V) (w : V × V → P) (H : P) (e : V × V) : P :=
  if e ∈ U then H else w e

def decode (G U : Pairs V) (w : V × V → P) (H : P) (B : Pairs V) :=
  if price (extend U w H) B ≤ radius G w then some B else none

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem mag (p : P) : 0 ≤ magnitude p ∧ p ≤ magnitude p ∧ 0 ≤ p + magnitude p := by
  unfold magnitude
  split <;> grind

omit [LT P] [Std.LawfulOrderLT P] [DecidableEq V] [DecidableLE P] in
theorem monotone_price (u v : V → P) (L : List V) (h : ∀ x ∈ L, u x ≤ v x) :
    price u L ≤ price v L := by
  induction L with
  | nil => exact Std.le_refl _
  | cons x xs ih =>
    exact OrderedAdd.add_le_add (h x List.mem_cons_self)
      (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

omit [DecidableEq V] [DecidableLE P] in
theorem nonneg (u : V → P) (h : ∀ x, 0 ≤ u x) (L : List V) : 0 ≤ price u L := by
  induction L with
  | nil => exact Std.le_refl _
  | cons x xs ih =>
    change 0 ≤ u x + price u xs
    have := h x
    grind

omit [DecidableEq V] [DecidableLE P] in
theorem one_le (u v : V → P) (h : ∀ x, 0 ≤ u x + v x) (L : List V) (e : V) (he : e ∈ L) :
    u e + v e ≤ price u L + price v L := by
  obtain ⟨pre,post,rfl⟩ := List.append_of_mem he
  have hp := List.perm_middle (a:=e) (l₁:=pre) (l₂:=post)
  rw [price_perm u hp,price_perm v hp]
  have ge : 0 ≤ price u (pre++post) + price v (pre++post) := by
    generalize pre++post = T
    induction T with
    | nil => change (0:P) ≤ 0+0; grind
    | cons x xs ih =>
      change 0 ≤ (u x + price u xs) + (v x + price v xs)
      have := h x
      grind
  change u e + v e ≤ (u e + price u (pre++post)) + (v e + price v (pre++post))
  grind

theorem upper (G U : Pairs V) (w : V × V → P) (H : P)
    (hd : ∀ e ∈ G, e ∉ U) (S : Pairs V) (hs : S.Sublist G) :
    price (extend U w H) S = price w S ∧ price w S ≤ radius G w := by
  have same : ∀ e ∈ S, extend U w H e = w e := fun e he => if_neg (hd e (hs.subset he))
  refine ⟨by unfold price; rw [List.map_congr_left same],?_⟩
  obtain ⟨T,hp⟩ := hs.exists_perm_append
  unfold radius
  rw [price_perm _ hp,price_append]
  have h := monotone_price w (magnitude ∘ w) S (fun e _ => (mag (w e)).2.1)
  have := nonneg (magnitude ∘ w) (fun e => (mag (w e)).1) T
  grind

theorem real_only (G U : Pairs V) (w : V × V → P) (H : P)
    (hd : ∀ e ∈ G, e ∉ U) (big : radius G w + radius G w < H)
    (B N : Pairs V) (part : (G++U).Perm (B++N))
    (cheap : price (extend U w H) B ≤ radius G w) :
    ∀ e ∈ B, e ∉ U := by
  let r := extend U (magnitude ∘ w) 0
  have sr : ∀ e, 0 ≤ r e := by
    intro e
    unfold r extend
    split
    · exact Std.le_refl _
    · exact (mag _).1
  have big0 := nonneg (magnitude ∘ w) (fun e => (mag (w e)).1) G
  change 0 ≤ radius G w at big0
  have pos : ∀ e, 0 ≤ extend U w H e + r e := by
    intro e
    by_cases hx : e ∈ U
    · simp only [r,extend,hx,↓reduceIte]; grind
    · simp only [r,extend,hx,↓reduceIte,Function.comp_apply]; exact (mag _).2.2
  have eq : price r G = radius G w := by
    have h : ∀ e ∈ G, r e = (magnitude ∘ w) e := fun e he => if_neg (hd e he)
    unfold radius price
    rw [List.map_congr_left h]
  have zero : price r U = 0 := by
    have hz : ∀ T : Pairs V, T ⊆ U → price r T = 0 := by
      intro T
      induction T with
      | nil => intro _; rfl
      | cons x xs ih =>
        intro h
        change r x + price r xs = 0
        rw [show r x = 0 from if_pos (h List.mem_cons_self),
          ih (fun _ he => h (List.mem_cons_of_mem _ he))]
        grind
    exact hz U (fun _ he => he)
  have ha := price_perm r part
  rw [price_append,price_append,eq,zero] at ha
  have hn := nonneg r sr N
  intro e he hu
  have hb := one_le (extend U w H) r pos B e he
  rw [show r e = 0 from if_pos hu,show extend U w H e = H from if_pos hu] at hb
  grind

variable [Field F]
theorem decoded_minimum (A : R → V → F) (rs : List R) (G U B : Pairs V)
    (w : V × V → P) (H : P) (hd : ∀ e ∈ G, e ∉ U)
    (big : radius G w + radius G w < H)
    (opt : Minimum A rs (G++U) (extend U w H) B) :
    (decode G U w H B = some B ∧ Minimum A rs G w B) ∨
    (decode G U w H B = none ∧ ∀ use : V × V → Bool, ¬ Basis A rs (ends (G.filter use))) := by
  have lb : ∀ use : V × V → Bool, Basis A rs (ends (G.filter use)) →
      price (extend U w H) B ≤ price w (G.filter use) ∧ price w (G.filter use) ≤ radius G w := by
    intro use hb
    have hm := opt.2.2 (fun e => if e ∈ U then false else use e)
    obtain ⟨he,hl⟩ := upper G U w H hd _ (List.filter_sublist (p:=use))
    rw [extend_selection G U hd use,he] at hm
    exact ⟨hm hb,hl⟩
  unfold decode
  split
  next cheap =>
    obtain ⟨N,hp⟩ := opt.1
    have real := real_only G U w H hd big B N hp cheap
    have eq := hp.filter (fun e => decide (e ∉ U))
    have g := List.filter_eq_self.mpr (fun e he => decide_eq_true (hd e he))
    have b := List.filter_eq_self.mpr (fun e he => decide_eq_true (real e he))
    have u := List.filter_eq_nil_iff.mpr (show ∀ e ∈ U, ¬ decide (e ∉ U) = true from
       fun e he => by simp [he])
    rw [List.filter_append,List.filter_append,g,b,u,List.append_nil] at eq
    have same : ∀ e ∈ B, extend U w H e = w e := fun e he => if_neg (real e he)
    have priceB : price (extend U w H) B = price w B := by
      unfold price
      rw [List.map_congr_left same]
    exact .inl ⟨rfl,⟨_,eq⟩,opt.2.1,fun use hb => priceB ▸ (lb use hb).1⟩
  next large =>
    refine .inr ⟨rfl,?_⟩
    intro use hb
    obtain ⟨h,h'⟩ := lb use hb
    exact large (Std.IsPreorder.le_trans _ _ _ h h')

variable [DecidableEq P] [DecidableEq F] [DecidableEq J]
theorem one_call (A : V → V → F) (rs : List V) (G U B : Pairs V)
    (w : V × V → P) (H : P) (hd : ∀ e ∈ G, e ∉ U)
    (big : radius G w + radius G w < H)
    (z : Data V V F P J) (ok : accept A rs (G++U) (extend U w H) B z = true) :
    Correct A rs G w (decode G U w H B) := by
  rcases decoded_minimum A rs G U B w H hd big (ParityCheck.sound _ _ _ _ _ _ ok) with
    ⟨he,hm⟩ | ⟨he,hn⟩
  · rw [he]; exact hm
  · rw [he]; exact hn

#print axioms mag
#print axioms monotone_price
#print axioms nonneg
#print axioms one_le
#print axioms upper
#print axioms real_only
#print axioms decoded_minimum
#print axioms one_call
end ParityPenalty
