import ParityProgressShape

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Dual slope on a panel which contains arbitrary complete ordinary lines,
one endpoint of each of some source lines, and all dummy pairs. Inactive
cuts can be nested arbitrarily and may have nonzero prices. -/
namespace ParityProgressSlope
open Lean.Grind ParityLayout ParityBridge ParityBud ParityOptimal ParityShieldTerm
  ParityDefect ParityProgressShape
variable {V K P T : Type} {G : Pairs V} {B : List V} {f : V → Bool}
  {S : K → V → Bool} {q q' : K → P} {ds us zs : List K} {a a' : V → P}
  {t : K → V × V} [IntModule P] {δ : P}

def hit (s : V → Bool) (f : V → Bool) (e : V × V) := one f e && s e.1

def fee (δ : P) (f : V → Bool) (S : K → V → Bool) (k : K) (e : V × V) :=
  if hit (S k) f e then δ else 0

theorem single_count (s : V → Bool) (real : ∀ e ∈ G, s e.1 = s e.2) :
    pop s ((ends G).filter f) % 2 = (G.filter (hit s f)).length % 2 := by
  induction G with
  | nil => rfl
  | cons e g ih =>
    obtain ⟨x,y⟩ := e
    have h : s x = s y := real _ List.mem_cons_self
    have l := ih (fun _ b => real _ (List.mem_cons_of_mem _ b))
    rw [ends,List.filter_cons (x:=(x,y))]
    cases x' : f x <;> cases y' : f y <;> cases r : s y <;>
      simp [hit,one,x',y',h,r,pop] <;> omega

theorem many (δ : P) (f : T → Bool) (xs : List T) :
    price (fun i => if f i then δ else 0) xs = copies δ (xs.filter f).length := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    unfold price at *
    cases h : f i <;> simp only [List.filter_cons,h,List.map_cons,List.sum_cons,
      Bool.false_eq_true,↓reduceIte,List.length_cons,ih] <;> first | rfl | grind

theorem swap (w : K → T → P) (xs : List T) (us : List K) :
    price (fun i => price (fun k => w k i) us) xs = price (fun k => price (w k) xs) us := by
  induction us with
  | nil =>
    induction xs with
    | nil => rfl
    | cons i is ih =>
      unfold price at *
      simp only [List.map_nil,List.map_cons,List.sum_cons,List.sum_nil] at *
      grind
  | cons k ks ih =>
    have sum : price (fun i => price (fun j => w j i) (k::ks)) xs =
        price (w k) xs + price (fun i => price (fun j => w j i) ks) xs := by
      clear ih
      induction xs with
      | nil => simp only [price,List.map_nil,List.sum_nil]; grind
      | cons i is h =>
        unfold price at *
        simp only [List.map_cons,List.sum_cons] at *
        grind
    rw [sum,ih]; rfl

theorem combine {xs : List T} {a b c : T → P} (h : ∀ x ∈ xs, a x = b x + c x) :
    price a xs = price b xs + price c xs := by
  induction xs with
  | nil => simp only [price,List.map_nil,List.sum_nil]; grind
  | cons x xs ih =>
    have e := ih (fun _ m => h _ (List.mem_cons_of_mem _ m))
    have j := h _ List.mem_cons_self
    unfold price at *
    simp only [List.map_cons,List.sum_cons]
    grind

theorem floor_append (S : K → V → Bool) (q : K → P) (u v : List K) (xs : List V) :
    floorCost S q (u++v) xs = floorCost S q u xs + floorCost S q v xs := by
  induction u with
  | nil => rw [List.nil_append,floorCost]; grind
  | cons k ks ih => rw [List.cons_append,floorCost,ih,floorCost]; grind

theorem floor_odd {xs : List V} (h : ∀ k ∈ ds, pop (S k) xs % 2 = 1) :
    floorCost S q ds xs = price q ds := by
  induction ds with
  | nil => rfl
  | cons k ks ih =>
    rw [floorCost,h _ List.mem_cons_self,ih (fun _ e => h _ (List.mem_cons_of_mem _ e)),
      copies,copies]
    unfold price
    simp only [List.map_cons,List.sum_cons]
    grind

theorem floor_same {xs : List V} (h : ∀ k ∈ zs, q' k = q k) :
    floorCost S q' zs xs = floorCost S q zs xs := by
  induction zs with
  | nil => rfl
  | cons k ks ih =>
    rw [floorCost,h _ List.mem_cons_self,ih (fun _ e => h _ (List.mem_cons_of_mem _ e)),floorCost]

variable [DecidableEq V]

/-- ds, us and zs list normal cuts (including dormant ones), maximal source
cuts, and the other source cuts. No order of nesting is used. -/
structure Motion (G : Pairs V) (B : List V) (S : K → V → Bool)
    (ds us zs : List K) (t : K → V × V) (a a' : V → P) (q q' : K → P) (δ : P) : Prop where
  real : ∀ k ∈ ds++us, ∀ e ∈ G, S k e.1 = S k e.2
  unique : ds.Nodup
  dummy : ∀ k ∈ ds++us, ∀ j ∈ ds, (S k (t j).1 ≠ S k (t j).2 ↔ k = j)
  outside : ∀ k ∈ us, k ∉ ds
  normal : ∀ k ∈ ds, ∀ e ∈ G, single B e = true → S k e.1 = false
  sparse : ∀ k ∈ us, (G.filter (fun e => single B e && S k e.1)).length ≤ 1
  separate : ∀ e ∈ G, single B e = true → (us.filter (fun k => S k e.1)).length ≤ 1
  df3 : ∀ k ∈ ds, a (t k).1 + a (t k).2 = q k
  df3' : ∀ k ∈ ds, a' (t k).1 + a' (t k).2 = q' k
  held : ∀ k ∈ zs, q' k = q k
  raise : ∀ k ∈ us, q' k = q k + δ
  pair : ∀ e ∈ G, single B e = false → a' e.1 + a' e.2 = a e.1 + a e.2
  source : ∀ e ∈ G, single B e = true → ∀ v, v = e.1 ∨ v = e.2 →
    a' v = if (us.filter (fun k => S k e.1)).isEmpty then a v - δ else a v

theorem cut_count (z : Motion G B S ds us zs t a a' q q' δ)
    (k : K) (hk : k ∈ ds++us) :
    pop (S k) (panel G (ds.map t) f) % 2 =
      ((G.filter (hit (S k) f)).length + crosses (S k) (ds.map t)) % 2 := by
  have h := single_count (f:=f) _ (z.real k hk)
  have h' := crossing_parity (S k) (ds.map t)
  unfold panel
  rw [pop_append]
  omega

theorem normal_odd (z : Motion G B S ds us zs t a a' q q' δ)
    (lines : ∀ e ∈ G, one f e = true → single B e = true)
    (k : K) (hk : k ∈ ds) :
    pop (S k) (panel G (ds.map t) f) % 2 = 1 := by
  have h := List.mem_append_left us hk
  have none : G.filter (hit (S k) f) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he p
    obtain ⟨x,y⟩ := Bool.and_eq_true _ _ |>.mp p
    have := z.normal _ hk _ he (lines e he x)
    grind
  rw [cut_count (f:=f) z _ h,none,own_dummy _ _ _ _ z.unique hk (z.dummy _ h)]
  rfl

theorem refine_filter {xs : List T} {p q : T → Bool}
    (h : ∀ i ∈ xs, p i = true → q i = true) : (xs.filter p).Sublist (xs.filter q) := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih =>
    have t := ih (fun _ m => h _ (List.mem_cons_of_mem _ m))
    cases hp : p x
    · cases hq : q x
      · simpa [hp,hq] using t
      · simpa [hp,hq] using t.cons x
    have hq := h _ List.mem_cons_self hp
    simpa [hp,hq] using t.cons_cons x

theorem source_odd (z : Motion G B S ds us zs t a a' q q' δ)
    (lines : ∀ e ∈ G, one f e = true → single B e = true)
    (k : K) (hk : k ∈ us) :
    pop (S k) (panel G (ds.map t) f) % 2 = (G.filter (hit (S k) f)).length := by
  have h := List.mem_append_right ds hk
  have none : crosses (S k) (ds.map t) = 0 := by
    apply no_cross
    intro e he
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
    exact Classical.byContradiction (fun ne => z.outside k hk ((z.dummy k h j hj).mp ne ▸ hj))
  have sub : (G.filter (hit (S k) f)).Sublist
      (G.filter (fun e => single B e && S k e.1)) := by
    apply refine_filter
    intro e he p
    obtain ⟨l,r⟩ := Bool.and_eq_true _ _ |>.mp p
    exact (Bool.and_eq_true _ _).mpr ⟨lines e he l,r⟩
  have cap := Nat.le_trans sub.length_le (z.sparse k hk)
  rw [cut_count (f:=f) z _ h,none]
  omega

theorem raised (z : Motion G B S ds us zs t a a' q q' δ)
    (lines : ∀ e ∈ G, one f e = true → single B e = true)
    (ks : List K) (sub : ks ⊆ us) :
    let vs := panel G (ds.map t) f
    floorCost S q' ks vs = floorCost S q ks vs + price (fun k => price (fee δ f S k) G) ks := by
  intro vs
  induction ks with
  | nil => simp only [floorCost,price,List.map_nil,List.sum_nil]; grind
  | cons k ks ih =>
    have hk := sub (List.mem_cons_self (a:=k))
    have step : copies (q' k) (pop (S k) vs % 2) =
        copies (q k) (pop (S k) vs % 2) + price (fee δ f S k) G := by
      unfold vs fee
      rw [source_odd z lines _ hk,z.raise _ hk,many]
      generalize (G.filter (hit (S k) f)).length = n
      induction n with
      | zero => rw [copies,copies,copies]; grind
      | succ n j => rw [copies,copies,copies,j]; grind
    rw [floorCost,floorCost,step,ih (fun _ h => sub (List.mem_cons_of_mem _ h))]
    unfold price
    simp only [List.map_cons,List.sum_cons]
    grind

omit [DecidableEq V] in
theorem line_price (a : V → P) (f : V → Bool) (G : Pairs V) :
    price a ((ends G).filter f) = price (fun e => price a ([e.1,e.2].filter f)) G := by
  induction G with
  | nil => rfl
  | cons e g ih =>
    obtain ⟨x,y⟩ := e
    rw [ends,show x::y::ends g = [x,y] ++ ends g from rfl,List.filter_append,price_append,ih]
    rfl

omit [DecidableEq V] in
theorem source_fee {e : V × V} (h : one f e = true)
    (sp : (us.filter (fun k => S k e.1)).length ≤ 1) :
    price (fun k => fee δ f S k e) us =
      if (us.filter (fun k => S k e.1)).isEmpty then 0 else δ := by
  unfold fee hit
  simp only [h,Bool.true_and,many]
  generalize us.filter (fun k => S k e.1) = xs at *
  cases xs with
  | nil => rfl
  | cons k ks =>
    simp only [List.length_cons] at sp
    have := List.length_eq_zero_iff.mp (show ks.length = 0 by omega)
    subst ks
    simp only [List.length_cons,List.length_nil,List.isEmpty_cons,Bool.false_eq_true,
      ↓reduceIte,copies]; grind

omit [DecidableEq V] in
theorem normal_fee {e : V × V} (h : one f e = false) :
    price (fun k => fee δ f S k e) us = 0 := by
  unfold fee hit
  rw [many,List.filter_eq_nil_iff.mpr (by simp [h])]; rfl

theorem line_delta (z : Motion G B S ds us zs t a a' q q' δ)
    (lines : ∀ e ∈ G, one f e = true → single B e = true)
    (e : V × V) (he : e ∈ G) (sub : f e.1 = true → f e.2 = true → single B e = false) :
    price a' ([e.1,e.2].filter f) + (if one f e then δ else 0) =
      price a ([e.1,e.2].filter f) + price (fun k => fee δ f S k e) us := by
  cases h : one f e
  · rw [normal_fee h,if_neg (by decide)]
    have same : f e.1 = f e.2 := by
      unfold one at h
      cases l : f e.1 <;> cases r : f e.2 <;> simp_all
    cases h' : f e.2
    · rw [h'] at same
      simp [same,h',price]
    rw [h'] at same
    have hp := z.pair e he (sub same h')
    simp only [List.filter_cons,List.filter_nil,h',same,↓reduceIte,price,List.map_cons,
      List.map_nil,List.sum_cons,List.sum_nil]
    grind
  · have v := lines _ he h
    rw [source_fee h (z.separate _ he v),if_pos rfl]
    have h₁ := z.source e he v _ (Or.inl rfl)
    have h₂ := z.source e he v _ (Or.inr rfl)
    unfold one at h
    cases l : f e.1 <;> cases r : f e.2 <;>
      simp only [l,r,List.filter_cons,List.filter_nil,↓reduceIte,Bool.false_eq_true,
        price,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at h ⊢ <;> grind

/-- The contribution from all selected source lines equals one step per
line. The contributions of the maximal source cuts are counted by both
row and column summation of a finite 0-1 incidence matrix. -/
theorem slope (z : Motion G B S ds us zs t a a' q q' δ)
    (lines : ∀ e ∈ G, one f e = true → single B e = true)
    (sub : ∀ e ∈ G, f e.1 = true → f e.2 = true → single B e = false) :
    let vs := panel G (ds.map t) f
    gap S (ds++us++zs) a' q' vs + copies δ (G.filter (one f)).length =
      gap S (ds++us++zs) a q vs := by
  intro vs
  have pair := fun e h => line_delta z lines e h (sub e h)
  have cost : price a' ((ends G).filter f) + copies δ (G.filter (one f)).length =
      price a ((ends G).filter f) + price (fun k => price (fee δ f S k) G) us := by
    rw [line_price,line_price,←many,←swap]
    apply Eq.trans (combine (xs:=G) (a:=fun e => price a' ([e.1,e.2].filter f) +
      (if one f e then δ else 0)) (fun _ _ => rfl)).symm
    exact combine pair
  have rise := raised z lines us (fun _ h => h)
  unfold gap
  rw [floor_append,floor_append,floor_append,floor_append,floor_same z.held,
    floor_odd (normal_odd z lines),floor_odd (normal_odd z lines),rise]
  unfold vs panel
  rw [price_append,price_append,dummy_price a q ds t z.df3,dummy_price a' q' ds t z.df3']
  grind

#print axioms single_count
#print axioms many
#print axioms swap
#print axioms combine
#print axioms floor_append
#print axioms floor_odd
#print axioms floor_same
#print axioms cut_count
#print axioms normal_odd
#print axioms refine_filter
#print axioms source_odd
#print axioms raised
#print axioms line_price
#print axioms source_fee
#print axioms normal_fee
#print axioms line_delta
#print axioms slope
end ParityProgressSlope
