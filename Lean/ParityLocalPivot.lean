import ParityLocalCut

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Weighted median used to locate the first overspending tie. The median
weights are counts of remaining positions, not monetary debits.
-/
namespace ParityLocalPivot
open ParityLocalCut
variable {P : Type}

def mass (xs : Debits P) := sumAt xs (fun _ => true)

theorem rearrange {xs ys : Debits P} (p : P → Bool) (eq : xs.Perm ys) :
    sumAt xs p = sumAt ys p := by
  induction eq with
  | nil => rfl
  | cons a _ ih => simp [sumAt] at *; assumption
  | swap => simp [sumAt]; omega
  | trans _ _ ih ik => exact ih.trans ik

def locate : Debits P → Nat → Option P
  | [], _ => none
  | a::xs, k => if k ≤ a.2 then some a.1 else locate xs (k - a.2)

variable [LE P] [Std.IsLinearOrder P] [DecidableLE P]

def sorted (xs : Debits P) := xs.Pairwise (fun a b => a.1 ≤ b.1)
def left (t : P) (xs : Debits P) := sumAt xs (fun z => decide (z ≤ t))
def right (t : P) (xs : Debits P) := sumAt xs (fun z => decide (t ≤ z))

theorem locate_spec {xs : Debits P} {k : Nat} (hs : sorted xs)
    (hk : 0 < k) (hb : k ≤ mass xs) :
    ∃ t ∈ xs.map Prod.fst, locate xs k = some t ∧
      k ≤ left t xs ∧ mass xs + 1 ≤ k + right t xs := by
  induction xs generalizing k with
  | nil => simp [mass,sumAt] at hb; omega
  | cons a xs ih =>
    obtain ⟨ha,ht⟩ := List.pairwise_cons.mp hs
    have hm : mass (a::xs) = a.2 + mass xs := by simp [mass,sumAt]
    rw [hm] at hb
    rw [locate,List.map_cons]
    split
    · refine ⟨a.1,List.mem_cons_self,rfl,?_,?_⟩
      · simp [left,sumAt,show a.1 ≤ a.1 by grind]; omega
      · have he : mass (a::xs) ≤ right a.1 (a::xs) := by
          apply sum_mono
          simp
          grind
        omega
    · obtain ⟨t,hm',he,hl,hr⟩ := ih ht (k:=k-a.2) (by omega) (by omega)
      have heq : a.1 ≤ t := by
        obtain ⟨b,hb',rfl⟩ := List.mem_map.mp hm'
        exact ha b hb'
      have leq : left t (a::xs) = a.2 + left t xs := by simp [left,sumAt,heq]
      have rg : right t xs ≤ right t (a::xs) := by
        simp [right,sumAt]
      exact ⟨t,List.mem_cons_of_mem _ hm',he,by omega,by omega⟩

def reorder (xs : Debits P) := xs.mergeSort (fun a b => decide (a.1 ≤ b.1))

theorem inorder (xs : Debits P) : sorted (reorder xs) := by
  let r := fun a b : P × Nat => decide (a.1 ≤ b.1)
  have tr : ∀ a b c, r a b = true → r b c = true → r a c = true := by
    simp [r]; grind
  have tot : ∀ a b, (r a b || r b a) = true := by
    simp [r]; grind
  simpa only [r,decide_eq_true_eq,sorted,reorder] using List.pairwise_mergeSort tr tot xs

def median (xs : Debits P) := locate (reorder xs) ((mass xs+1)/2)

theorem median_spec {xs : Debits P} (hp : 0 < mass xs) :
    ∃ t ∈ xs.map Prod.fst, median xs = some t ∧
      mass xs ≤ 2 * left t xs ∧ mass xs ≤ 2 * right t xs := by
  have perm : (reorder xs).Perm xs := List.mergeSort_perm xs _
  have eq : mass (reorder xs) = mass xs := rearrange _ perm
  obtain ⟨t,ht,he,hl,hr⟩ := locate_spec (inorder xs) (k:=(mass xs+1)/2) (by omega) (by omega)
  have el : left t (reorder xs) = left t xs := rearrange _ perm
  have er : right t (reorder xs) = right t xs := rearrange _ perm
  exact ⟨t,(perm.map Prod.fst).mem_iff.mp ht,he,by omega,by omega⟩

abbrev Lanes (P : Type) := List (Debits P)

def middle (xs : Debits P) := xs[xs.length / 2]?.map (fun a => (a.1,xs.length))
def samples (rs : Lanes P) := rs.filterMap middle
def positions (rs : Lanes P) := rs.flatten.length
def pivot (rs : Lanes P) := median (samples rs)
def ordered (rs : Lanes P) := ∀ xs ∈ rs, sorted xs

omit [LE P] [Std.IsLinearOrder P] [DecidableLE P] in
theorem middle_nonempty (xs : Debits P) (h : 0 < xs.length) :
    middle xs = some (xs[xs.length/2]'(by omega) |>.1,xs.length) := by
  simp [middle,List.getElem?_eq_getElem (show xs.length/2 < xs.length by omega)]

omit [LE P] [Std.IsLinearOrder P] [DecidableLE P] in
theorem sample_weight (rs : Lanes P) : mass (samples rs) = positions rs := by
  induction rs with
  | nil => rfl
  | cons xs rs ih =>
    by_cases h : 0 < xs.length
    · simp only [samples,positions,List.filterMap_cons,middle_nonempty xs h,List.flatten_cons,
        List.length_append,mass,sumAt,List.map_cons,List.sum_cons,if_true] at ih ⊢
      omega
    · have : xs = [] := by simpa using h
      subst xs
      simpa [samples,middle,positions] using ih

omit [LE P] [Std.IsLinearOrder P] [DecidableLE P] in
theorem sample_mem {t : P} {rs : Lanes P} (h : t ∈ (samples rs).map Prod.fst) :
    t ∈ rs.flatten.map Prod.fst := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
  obtain ⟨xs,hx,hm⟩ := List.mem_filterMap.mp ha
  by_cases e : 0 < xs.length
  · rw [middle_nonempty xs e] at hm
    cases hm
    exact List.mem_map.mpr ⟨_,List.mem_flatten.mpr ⟨xs,hx,List.getElem_mem _⟩,rfl⟩
  · have : xs = [] := by simpa using e
    simp [this,middle] at hm

def below (t : P) (a : P × Nat) := !(decide (t ≤ a.1))
def above (t : P) (a : P × Nat) := !(decide (a.1 ≤ t))

theorem halves (t : P) (xs : Debits P) (hs : sorted xs) (h : 0 < xs.length) :
    let z := (xs[xs.length/2]'(by omega)).1
    (t ≤ z → 2*(xs.filter (below t)).length ≤ xs.length) ∧
    (z ≤ t → 2*(xs.filter (above t)).length ≤ xs.length) := by
  have ho := List.pairwise_iff_getElem.mp hs
  have hm : xs.length/2 < xs.length := by omega
  intro z
  constructor
  · intro he
    have empty : (xs.drop (xs.length/2)).filter (below t) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro a ha
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ha
      rw [List.getElem_drop]
      simp only [below,Bool.not_eq_true',decide_eq_false_iff_not]
      by_cases e : i=0
      · subst i; simpa using he
      · have := ho (xs.length/2) (xs.length/2+i) hm
          (by rw [List.length_drop] at hi; omega) (by omega)
        unfold z at he
        grind
    have eq := List.take_append_drop (xs.length/2) xs
    have lt := List.length_filter_le (below t) (xs.take (xs.length/2))
    rw [List.length_take] at lt
    conv => lhs; arg 2; arg 1; arg 2; rw [← eq]
    rw [List.filter_append,empty,List.append_nil]
    omega
  · intro he
    have empty : (xs.take (xs.length/2+1)).filter (above t) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro a ha
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ha
      rw [List.getElem_take]
      rw [List.length_take] at hi
      simp only [above,Bool.not_eq_true',decide_eq_false_iff_not]
      by_cases e : i=xs.length/2
      · subst i; simpa using he
      · have := ho i (xs.length/2) (by omega) hm (by omega)
        unfold z at he
        grind
    have eq := List.take_append_drop (xs.length/2+1) xs
    have lt := List.length_filter_le (above t) (xs.drop (xs.length/2+1))
    rw [List.length_drop] at lt
    conv => lhs; arg 2; arg 1; arg 2; rw [← eq]
    rw [List.filter_append,empty,List.nil_append]
    omega

def keep (f : P × Nat → Bool) (rs : Lanes P) := rs.map (List.filter f)

omit [LE P] [Std.IsLinearOrder P] [DecidableLE P] in
theorem keep_flat (f : P × Nat → Bool) (rs : Lanes P) :
    (keep f rs).flatten = rs.flatten.filter f := by
  induction rs <;> simp [keep] at *

omit [Std.IsLinearOrder P] [DecidableLE P] in
theorem keep_sorted {rs : Lanes P} (h : ordered rs) (f : P × Nat → Bool) :
    ordered (keep f rs) := by
  intro xs hx
  obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp hx
  exact (h ys hy).filter _

theorem both_halves (t : P) {rs : Lanes P} (hs : ordered rs) :
    2*positions (keep (below t) rs) + right t (samples rs) ≤ 2*positions rs ∧
    2*positions (keep (above t) rs) + left t (samples rs) ≤ 2*positions rs := by
  induction rs with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons xs rs ih =>
    have tail := ih (fun ys hy => hs ys (List.mem_cons_of_mem xs hy))
    by_cases h : 0 < xs.length
    · have both := halves t xs (hs xs List.mem_cons_self) h
      have lb := List.length_filter_le (below t) xs
      have la := List.length_filter_le (above t) xs
      simp only [keep,positions,List.map_cons,List.flatten_cons,List.length_append,samples,
        List.filterMap_cons,middle_nonempty xs h,right,left,sumAt,List.sum_cons,decide_eq_true_eq] at tail ⊢
      dsimp only at both
      constructor <;> split <;> grind
    · have : xs = [] := by simpa using h
      subst xs
      simpa [keep,positions,samples,middle] using tail

theorem shrink {rs : Lanes P} (hs : ordered rs) (hp : 0 < positions rs) :
    ∃ t ∈ rs.flatten.map Prod.fst, pivot rs = some t ∧
     4*positions (keep (below t) rs) ≤ 3*positions rs ∧
     4*positions (keep (above t) rs) ≤ 3*positions rs := by
  have hm := sample_weight rs
  obtain ⟨t,ht,he,hl,hr⟩ := median_spec (xs:=samples rs) (by omega)
  obtain ⟨l,r⟩ := both_halves t hs
  exact ⟨t,sample_mem ht,he,by omega,by omega⟩

#print axioms rearrange
#print axioms locate_spec
#print axioms inorder
#print axioms median_spec
#print axioms middle_nonempty
#print axioms sample_weight
#print axioms sample_mem
#print axioms halves
#print axioms keep_flat
#print axioms keep_sorted
#print axioms both_halves
#print axioms shrink
end ParityLocalPivot
