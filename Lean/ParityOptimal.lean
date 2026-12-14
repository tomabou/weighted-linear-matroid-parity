import ParityBud

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
A direct exchange proof of the terminal optimality certificate.

An alternative basis is presented by its removed and added pairs. Its certified
exchange minor contains all dummy vertices. We prove that a nonzero Laplace
determinant of that minor implies that the exchange does not reduce the cost.
The correspondence of original bases with these minors (BT1, pivot/symmetric
difference) belongs to the representation layer, not to this theorem.
-/
namespace ParityOptimal
open ParityBud Lean.Grind
variable {V K F P : Type}

section Determinant
variable [CommRing F]

-- Expand the first row. Columns in pre have already received their term.
def expand (row : V → F) (recDet : List V → F) (pre : List V) :
    List V → F
  | [] => 0
  | y :: ys => row y * recDet (pre ++ ys) -
      expand row recDet (pre ++ [y]) ys

def minor (A : V → V → F) : List V → List V → F
  | [], cs => if cs.isEmpty then 1 else 0
  | x::xs, cs => expand (A x) (minor A xs) [] cs

theorem expand_term (r : V → F) (g : List V → F) (pre ys : List V)
    (hne : expand r g pre ys ≠ 0) :
    ∃ y rest, (pre ++ ys).Perm (y::rest) ∧ r y ≠ 0 ∧ g rest ≠ 0 := by
  induction ys generalizing pre with
  | nil => simp [expand] at hne
  | cons y ys ih =>
    rw [expand] at hne
    by_cases h : r y * g (pre ++ ys) = 0
    · have hn : expand r g (pre ++ [y]) ys ≠ 0 := by grind
      obtain ⟨z, rest, hp, hr, hg⟩ := ih _ hn
      rw [List.append_assoc, List.singleton_append] at hp
      exact ⟨z, rest, hp, hr, hg⟩
    · exact ⟨y, pre ++ ys, List.perm_middle, by grind, by grind⟩

theorem minor_matching (A : V → V → F) (xs ys : List V)
    (hne : minor A xs ys ≠ 0) :
    ∃ m, (ends m).Perm (xs ++ ys) ∧ ∀ e ∈ m, A e.1 e.2 ≠ 0 := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨[], .refl [], by simp⟩
    | cons y ys => simp [minor] at hne
  | cons x xs ih =>
    rw [minor] at hne
    obtain ⟨y, rest, hp, hxy, hg⟩ := expand_term _ _ _ _ hne
    obtain ⟨m, hm, edges⟩ := ih _ hg
    refine ⟨(x,y)::m, ?_, ?_⟩
    · simp only [List.nil_append] at hp
      have step : (y :: ends m).Perm (xs ++ y::rest) :=
        (hm.cons y).trans List.perm_middle.symm
      exact (step.trans (hp.symm.append_left xs)).cons x
    · intro e he
      rcases List.mem_cons.mp he with he|he
      · exact he.symm ▸ hxy
      · exact edges e he
end Determinant

theorem pop_append (s : V → Bool) (xs ys : List V) :
    pop s (xs++ys) = pop s xs + pop s ys := by
  induction xs with
  | nil => simp [pop]
  | cons x xs ih => simp only [List.cons_append,pop,ih]; omega

/-- No real pair crosses a blossom. Exactly its own dummy pair crosses it. -/
theorem exchange_odd (s : V → Bool) (removed added dummy : List (V × V))
    (hr : crosses s removed = 0) (ha : crosses s added = 0)
    (hd : crosses s dummy = 1) :
    pop s (ends removed ++ ends added ++ ends dummy) % 2 = 1 := by
  rw [pop_append,pop_append]
  have h₁ := crossing_parity s removed
  have h₂ := crossing_parity s added
  have h₃ := crossing_parity s dummy
  omega

section Prices
variable [IntModule P]
theorem price_append (a : V → P) (xs ys : List V) :
    price a (xs ++ ys) = price a xs + price a ys := by
  induction xs with
  | nil => simp only [price, List.nil_append,List.map_nil,List.sum_nil]; grind
  | cons x xs ih =>
    unfold price at *
    simp only [List.cons_append,List.map_cons,List.sum_cons,ih]
    grind

theorem head_price (a : V → P) (e : V × V) (es : List (V × V)) :
    price a (ends (e::es)) = (a e.1+a e.2) + price a (ends es) := by
  cases e
  simp only [ends,price,List.map_cons,List.sum_cons]
  grind

theorem signed_price (a : V → P) (w : V × V → P) (es : List (V × V))
    (h : ∀ e ∈ es, a e.1 + a e.2 = w e) :
    price a (ends es) = price w es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [head_price, h e List.mem_cons_self,
        ih (fun z hz => h z (List.mem_cons_of_mem e hz))]
    rfl

theorem removed_price (a : V → P) (w : V × V → P) (es : List (V × V))
    (h : ∀ e ∈ es, a e.1 + a e.2 = -(w e)) :
    price a (ends es) = -(price w es) := by
  rw [signed_price a (fun e => -(w e)) es h]
  induction es with
  | nil => simp only [price,List.map_nil,List.sum_nil]; grind
  | cons e es ih =>
    unfold price at *
    simp only [List.map_cons,List.sum_cons]; grind

theorem dummy_price (a : V → P) (q : K → P) (cs : List K) (t : K → V × V)
    (h : ∀ c ∈ cs, a (t c).1 + a (t c).2 = q c) :
    price a (ends (cs.map t)) = price q cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons, head_price, h c List.mem_cons_self,
        ih (fun z hz => h z (List.mem_cons_of_mem c hz))]
    rfl

variable [LE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem all_odd (s : K → V → Bool) (q : K → P) (cs : List K) (m : List (V × V))
    (hn : ∀ c ∈ cs, 0 ≤ q c) (ho : ∀ c ∈ cs, pop (s c) (ends m) % 2 = 1) :
    price q cs ≤ cost (sep s q cs) m := by
  induction cs with
  | nil => rw [cost_nil]; simp only [price,List.map_nil,List.sum_nil]; grind
  | cons c cs ih =>
    have h := ho c List.mem_cons_self
    rw [← crossing_parity] at h
    have lo : q c ≤ copies (q c) (crosses (s c) m) := by
      cases he : crosses (s c) m with
      | zero => omega
      | succ j =>
        have := copies_nonneg (hn c List.mem_cons_self) j
        rw [copies]; grind
    have hi := ih (fun k hk => hn k (List.mem_cons_of_mem c hk))
                  (fun k hk => ho k (List.mem_cons_of_mem c hk))
    rw [cost_cons]
    exact OrderedAdd.add_le_add lo hi

variable [CommRing F]

theorem certified_exchange
    (A : V → V → F) (a : V → P) (s : K → V → Bool) (q : K → P)
    (cs : List K) (t : K → V × V) (w : V × V → P)
    (removed added : List (V × V)) (xs ys : List V)
    (layout : (xs++ys).Perm (ends removed ++ ends added ++ ends (cs.map t)))
    (nonsing : minor A xs ys ≠ 0)
    (nonneg : ∀ c ∈ cs, 0 ≤ q c)
    (cuts : ∀ c ∈ cs, crosses (s c) removed = 0 ∧
       crosses (s c) added = 0 ∧ crosses (s c) (cs.map t) = 1)
    (df1r : ∀ e ∈ removed, a e.1 + a e.2 = -(w e))
    (df1a : ∀ e ∈ added, a e.1 + a e.2 = w e)
    (df2 : ∀ x y, A x y ≠ 0 → sep s q cs x y ≤ a x + a y)
    (df3 : ∀ c ∈ cs, a (t c).1 + a (t c).2 = q c) :
    price w removed ≤ price w added := by
  obtain ⟨m, hm, support⟩ := minor_matching A xs ys nonsing
  have cov := hm.trans layout
  have odd : ∀ c ∈ cs, pop (s c) (ends m) % 2 = 1 := by
    intro c hc
    obtain ⟨hr,ha,hd⟩ := cuts c hc
    rw [pop_perm _ cov]
    exact exchange_odd _ _ _ _ hr ha hd
  have floor := all_odd s q cs m nonneg odd
  have ceiling := cost_dual (m:=m) (a:=a) (Q:=sep s q cs)
    (fun e he => df2 _ _ (support e he))
  rw [price_perm a cov, price_append, price_append, removed_price a w removed df1r,
      signed_price a w added df1a, dummy_price a q cs t df3] at ceiling
  grind


/-- Set the top left entry of the bordered pivot minor to zero. Its
determinant is the numerator of the correction, up to sign. Expanding the
first row forces a crossing, so no separate matching hypothesis is needed. -/
theorem border_zero
    (A : V → V → F) (a : V → P) (s : K → V → Bool) (q : K → P)
    (cs : List K) (x y : V) (xs ys : List V) (J : K)
    (zeroEntry : A x y = 0)
    (hn : ∀ c ∈ cs, 0 ≤ q c)
    (he : ∀ c ∈ cs, 0 < q c → pop (s c) (xs++ys) % 2 = 0)
    (hJ : J ∈ cs) (hpos : 0 < q J)
    (hx : s J x = true) (hy : s J y = true)
    (hz : ∀ z ∈ xs++ys, s J z = false)
    (hprice : price a (xs++ys) = 0)
    (hdual : ∀ u v, A u v ≠ 0 → sep s q cs u v ≤ a u + a v)
    (htight : sep s q cs x y = a x + a y) :
    minor A (x::xs) (y::ys) = 0 := by
  apply Classical.byContradiction
  intro hne
  rw [minor] at hne
  obtain ⟨z,rest,hp,hxz,hrest⟩ := expand_term _ _ _ _ hne
  simp only [List.nil_append] at hp
  have hz' : z ∈ ys := by
    have mem := hp.mem_iff.mpr (List.mem_cons_self (a:=z) (l:=rest))
    rcases List.mem_cons.mp mem with eq|ht
    · exact False.elim (hxz (by rw [eq,zeroEntry]))
    · exact ht
  obtain ⟨m,hm,hets⟩ := minor_matching A xs rest hrest
  have step : (z::ends m).Perm (xs++z::rest) :=
    (hm.cons z).trans List.perm_middle.symm
  have cov : (ends ((x,z)::m)).Perm (x::y::(xs++ys)) :=
    ((step.trans (hp.symm.append_left xs)).trans List.perm_middle).cons x
  apply no_tight_matching cov hn he hJ hpos hx hy hz _ hprice _ htight
  · exact ⟨z, List.mem_append.mpr (Or.inr hz'), Or.inl List.mem_cons_self⟩
  · intro e hem
    rcases List.mem_cons.mp hem with eq|he'
    · subst e
      exact hdual _ _ hxz
    · exact hdual _ _ (hets e he')

end Prices

#print axioms expand_term
#print axioms minor_matching
#print axioms pop_append
#print axioms exchange_odd
#print axioms price_append
#print axioms head_price
#print axioms signed_price
#print axioms removed_price
#print axioms dummy_price
#print axioms all_odd
#print axioms certified_exchange
#print axioms border_zero
end ParityOptimal
