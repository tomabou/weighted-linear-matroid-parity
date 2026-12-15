import FiveScan

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Persistent tree for a single height-ordered endpoint list.
Each nonempty subtree caches its common block, or none if mixed.
Each range cut and each pop follows a single root-to-leaf path. -/
namespace FiveScanIndex
variable {V K : Type}

inductive Tree (V K : Type) where
  | nil
  | node (key : Option K) (l : Tree V K) (x : V) (r : Tree V K)

def items : Tree V K → List V
  | .nil => []
  | .node _ l x r => items l ++ x::items r

def depth : Tree V K → Nat
  | .nil => 0
  | .node _ l _ r => max (depth l) (depth r) + 1

variable [DecidableEq K] (f : V → K)

def same (k : K) : Tree V K → Bool
  | .nil => true
  | .node m _ _ _ => decide (m = some k)

def Good : Tree V K → Prop
  | .nil => True
  | .node m l x r => Good l ∧ Good r ∧
    ∀ k, m = some k ↔ (∀ y ∈ items l, f y = k) ∧ f x = k ∧ (∀ y ∈ items r, f y = k)

theorem all_iff {t : Tree V K} (h : Good f t) (k : K) :
    same k t = true ↔ ∀ x ∈ items t, f x = k := by
  cases t with
  | nil => simp [same,items]
  | node m l x r => simp [same,items,h.2.2 k]; grind

def join (l : Tree V K) (x : V) (r : Tree V K) :=
  Tree.node (if same (f x) l && same (f x) r then some (f x) else none) l x r

theorem joined {l r : Tree V K} (x : V) (hl : Good f l) (hr : Good f r) :
    Good f (join f l x r) := by
  refine ⟨hl,hr,?_⟩
  intro k
  simp only [Bool.and_eq_true,all_iff f hl,all_iff f hr]
  split <;> grind

def build : Nat → List V → Tree V K
  | 0, _ => .nil
  | n+1, xs =>
    let i := xs.length/2
    match xs.drop i with
    | [] => .nil
    | x::ys => join f (build n (xs.take i)) x (build n ys)

theorem built (n : Nat) (xs : List V) (sz : xs.length < 2^n) :
    Good f (build f n xs) ∧ items (build f n xs) = xs ∧ depth (build f n xs) ≤ n := by
  induction n generalizing xs with
  | zero =>
    have eq : xs = [] := List.length_eq_zero_iff.mp (by rw [Nat.pow_zero] at sz; omega)
    subst xs; exact ⟨trivial,rfl,Nat.le_refl _⟩
  | succ n ih =>
    rw [Nat.pow_succ] at sz
    let i := xs.length/2
    have split := List.take_append_drop i xs
    simp only [build]
    generalize hu : xs.length/2 = j at *
    subst j
    cases e : xs.drop i with
    | nil =>
      have l := congrArg List.length e
      simp [i] at l
      have eq : xs = [] := List.length_eq_zero_iff.mp (by omega)
      subst xs; exact ⟨trivial,rfl,Nat.zero_le _⟩
    | cons x ys =>
      have l := congrArg List.length e
      simp only [List.length_drop,List.length_cons,i] at l
      obtain ⟨gl,ml,dl⟩ := ih (xs.take i) (by simp [i]; omega)
      obtain ⟨gr,mr,dr⟩ := ih ys (by omega)
      rw [e] at split
      simp only [← show i = xs.length/2 by rfl]
      exact ⟨joined f x gl gr,by simp only [join,items,ml,mr,split],
        by simp only [join,depth]; omega⟩

def lower (p : V → Bool) : Tree V K → Tree V K
  | .nil => .nil
  | .node _ l x r => if p x then join f (lower p l) x r else lower p r

def upper (p : V → Bool) : Tree V K → Tree V K
  | .nil => .nil
  | .node _ l x r => if p x then join f l x (upper p r) else upper p l

theorem low (p : V → Bool) {t : Tree V K} (h : Good f t)
    (ord : (items t).Pairwise (fun x y => p x = true → p y = true)) :
    Good f (lower f p t) ∧ items (lower f p t) = (items t).filter p ∧
      depth (lower f p t) ≤ depth t := by
  induction t with
  | nil => exact ⟨trivial,rfl,Nat.le_refl _⟩
  | node m l x r il ir =>
    obtain ⟨gl,gr,_⟩ := h
    obtain ⟨ol,orr,cross⟩ := List.pairwise_append.mp ord
    obtain ⟨after,orr⟩ := List.pairwise_cons.mp orr
    rw [lower]
    split
    · rename_i yes
      obtain ⟨g,w,d⟩ := il gl ol
      have keep : (items r).filter p = items r :=
        List.filter_eq_self.mpr (fun y m => after y m yes)
      exact ⟨joined f x g gr,by simp [join,items,w,yes,keep],by simp [join,depth]; omega⟩
    · rename_i no
      obtain ⟨g,w,d⟩ := ir gr orr
      have gone : (items l).filter p = [] := List.filter_eq_nil_iff.mpr
        (fun y m e => no (cross y m x List.mem_cons_self e))
      exact ⟨g,by simp [items,w,no,gone],by simp only [depth]; omega⟩

theorem high (p : V → Bool) {t : Tree V K} (h : Good f t)
    (ord : (items t).Pairwise (fun x y => p y = true → p x = true)) :
    Good f (upper f p t) ∧ items (upper f p t) = (items t).filter p ∧
      depth (upper f p t) ≤ depth t := by
  induction t with
  | nil => exact ⟨trivial,rfl,Nat.le_refl _⟩
  | node m l x r il ir =>
    obtain ⟨gl,gr,_⟩ := h
    obtain ⟨ol,orr,cross⟩ := List.pairwise_append.mp ord
    obtain ⟨after,orr⟩ := List.pairwise_cons.mp orr
    rw [upper]
    split
    · rename_i yes
      obtain ⟨g,w,d⟩ := ir gr orr
      have keep : (items l).filter p = items l :=
        List.filter_eq_self.mpr (fun y m => cross y m x List.mem_cons_self yes)
      exact ⟨joined f x gl g,by simp [join,items,w,yes,keep],by simp [join,depth]; omega⟩
    · rename_i no
      obtain ⟨g,w,d⟩ := il gl ol
      have gone : (items r).filter p = [] := List.filter_eq_nil_iff.mpr
        (fun y m e => no (after y m e))
      exact ⟨g,by simp [items,w,no,gone],by simp only [depth]; omega⟩

def extract (k : K) : Tree V K → Option V × Tree V K
  | .nil => (none,.nil)
  | .node _ l x r =>
    if same k l then
      if f x = k then extract k r else (some x,r)
    else
      let z := extract k l
      (z.1,join f z.2 x r)

def remaining (k : K) (t : Tree V K) := (items t).filter (fun x => decide (f x ≠ k))

theorem popped (k : K) {t : Tree V K} (h : Good f t) :
    Good f (extract f k t).2 ∧ (extract f k t).1 = (remaining f k t).head? ∧
    remaining f k (extract f k t).2 = (remaining f k t).tail ∧
    depth (extract f k t).2 ≤ depth t := by
  induction t with
  | nil => exact ⟨trivial,rfl,rfl,Nat.le_refl _⟩
  | node m l x r il ir =>
    obtain ⟨gl,gr,_⟩ := h
    have empty : same k l = true ↔ remaining f k l = [] := by
      simp [all_iff f gl,remaining,List.filter_eq_nil_iff]
    have eq : remaining f k (.node m l x r) = remaining f k l ++
        if f x = k then remaining f k r else x :: remaining f k r := by
      by_cases hx : f x = k <;> simp [remaining,items,hx]
    rw [extract,eq]
    split
    · rename_i yes
      rw [empty.mp yes,List.nil_append]
      split
      · obtain ⟨g,a,b,d⟩ := ir gr
        exact ⟨g,a,b,by simp only [depth]; omega⟩
      · exact ⟨gr,rfl,rfl,by simp only [depth]; omega⟩
    · rename_i no
      obtain ⟨g,a,b,d⟩ := il gl
      have ne := mt empty.mpr no
      have ht : remaining f k (join f (extract f k l).2 x r) =
          remaining f k (extract f k l).2 ++
          if f x = k then remaining f k r else x :: remaining f k r := by
        by_cases hx : f x = k <;> simp [remaining,join,items,hx]
      refine ⟨joined f x g gr,?_,?_,?_⟩
      · simp only [a]
        cases e : remaining f k l with
        | nil => contradiction
        | cons => rfl
      · rw [ht,b]
        cases e : remaining f k l with
        | nil => contradiction
        | cons => rfl
      · simp only [join,depth]; omega

structure Index (f : V → K) (n : Nat) where
  t : Tree V K
  good : Good f t
  bound : depth t ≤ n

variable {n : Nat}

def pop (k : K) (d : Index f n) : Option (V × Index f n) :=
  let z := extract f k d.t
  let h := popped f k d.good
  z.1.map fun x => (x,⟨z.2,h.1,Nat.le_trans h.2.2.2 d.bound⟩)

theorem recover (k : K) (d : Index f n) :
    FiveScanTree.rest (fun t : Index f n => remaining f k t.t) (pop f k d) =
      remaining f k d.t := by
  obtain ⟨_,a,b,_⟩ := popped f k d.good
  unfold pop
  dsimp only
  rw [a]
  cases e : remaining f k d.t with
  | nil => rfl
  | cons y ys =>
    change y :: remaining f k (extract f k d.t).2 = y :: ys
    rw [b,e,List.tail_cons]

#print axioms all_iff
#print axioms joined
#print axioms built
#print axioms low
#print axioms high
#print axioms popped
#print axioms recover
end FiveScanIndex
