import Std

/-!
# Deterministic comparison of linear combinations of digit vectors

Blocks and their coordinates are listed from most to least significant.
All arithmetic here is in ℤ, including when the matroid field has positive
characteristic. A common positive scale can clear fractional coefficients.

The counters in this file measure reads of Gram entries and stored digits.
They omit the separate cost of building and maintaining the tables, word
size, memory addressing and the execution of the matroid search.
-/

namespace WordGram

variable {K D B : Type}

abbrev Terms (K : Type) := List (K × Int)

def combination (V : K → D → Int) : Terms K → D → Int
  | [], _ => 0
  | (i,a) :: xs, d => a * V i d + combination V xs d

def dot (v w : D → Int) : List D → Int
  | [] => 0
  | d :: ds => v d * w d + dot v w ds

theorem dot_comm (v w : D → Int) (ds : List D) :
    dot v w ds = dot w v ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih => rw [dot, dot, ih, Int.mul_comm (v d)]

theorem dot_zero (w : D → Int) (ds : List D) :
    dot (fun _ => 0) w ds = 0 := by
  induction ds <;> simp_all [dot]

theorem dot_linear (a : Int) (u v w : D → Int) (ds : List D) :
    dot (fun d => a * u d + v d) w ds = a * dot u w ds + dot v w ds := by
  induction ds with
  | nil => simp [dot]
  | cons d ds ih =>
    simp only [dot, ih, Int.add_mul, Int.mul_add, Int.mul_assoc]
    omega

theorem dot_scale (a : Int) (v w : D → Int) (ds : List D) :
    dot (fun d => a * v d) w ds = a * dot v w ds := by
  simpa only [dot_zero, Int.add_zero] using dot_linear a v (fun _ => 0) w ds

theorem norm_nonneg (v : D → Int) (ds : List D) : 0 ≤ dot v v ds := by
  induction ds with
  | nil => exact Int.le_refl 0
  | cons d ds ih =>
    have h : 0 ≤ v d * v d := by simpa only [Int.pow_succ, Int.pow_zero, Int.one_mul] using Int.sq_nonneg (v d)
    exact Int.add_nonneg h ih

theorem norm_zero_iff (v : D → Int) (ds : List D) :
    dot v v ds = 0 ↔ ∀ d ∈ ds, v d = 0 := by
  induction ds with
  | nil => simp [dot]
  | cons d ds ih =>
    rw [dot, List.forall_mem_cons, ← ih]
    have h : 0 ≤ v d * v d := by simpa only [Int.pow_succ, Int.pow_zero, Int.one_mul] using Int.sq_nonneg (v d)
    have h' := norm_nonneg v ds
    constructor
    · intro eq
      have z : v d * v d = 0 := by omega
      exact ⟨(Int.mul_eq_zero.mp z).elim id id, by omega⟩
    · rintro ⟨z, t⟩
      simp [z,t]

/-- Evaluate a row with one read of the supplied column per term. -/
def row (column : K → Int) : Terms K → Int × Nat
  | [] => (0,0)
  | (i,a) :: xs =>
    let r := row column xs
    (a * column i + r.1, r.2 + 1)

theorem row_reads (column : K → Int) (xs : Terms K) :
    (row column xs).2 = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [row,ih]

theorem row_dot (V : K → D → Int) (w : D → Int) (ds : List D) (xs : Terms K) :
    (row (fun i => dot (V i) w ds) xs).1 = dot (combination V xs) w ds := by
  induction xs with
  | nil => exact (dot_zero w ds).symm
  | cons x xs ih =>
    obtain ⟨i,a⟩ := x
    change a * dot (V i) w ds + (row _ xs).1 = dot (fun d => a * V i d + combination V xs d) w ds
    rw [ih,dot_linear]

/-- Evaluate xᵀGy from a table. Repeated indices and negative weights are allowed. -/
def bilinear (G : K → K → Int) (xs : Terms K) : Terms K → Int × Nat
  | [] => (0,0)
  | (j,a) :: ys =>
    let r := row (fun i => G i j) xs
    let s := bilinear G xs ys
    (a * r.1 + s.1, r.2 + s.2)

theorem bilinear_reads (G : K → K → Int) (xs ys : Terms K) :
    (bilinear G xs ys).2 = xs.length * ys.length := by
  induction ys with
  | nil => simp [bilinear]
  | cons y ys ih =>
    simp only [bilinear, row_reads, ih, List.length_cons, Nat.mul_succ]
    omega

def gram (V : K → D → Int) (ds : List D) (i j : K) := dot (V i) (V j) ds

theorem bilinear_dot (V : K → D → Int) (ds : List D) (xs ys : Terms K) :
    (bilinear (gram V ds) xs ys).1 = dot (combination V xs) (combination V ys) ds := by
  rw [dot_comm]
  induction ys with
  | nil => exact (dot_zero _ ds).symm
  | cons y ys ih =>
    obtain ⟨j,a⟩ := y
    change a * (row (fun i => dot (V i) (V j) ds) xs).1 +
      (bilinear (gram V ds) xs ys).1 =
      dot (fun d => a * V j d + combination V ys d) (combination V xs) ds
    rw [row_dot, ih, dot_linear, dot_comm (V j)]

theorem block_zero_iff (V : K → D → Int) (ds : List D) (xs : Terms K) :
    (bilinear (gram V ds) xs xs).1 = 0 ↔ ∀ d ∈ ds, combination V xs d = 0 := by
  rw [bilinear_dot, norm_zero_iff]

/-- Insert an exact linear combination divided by a nonzero scale.
The old-to-new entry uses one row evaluation. The diagonal uses one
quadratic evaluation. This also covers a half step when all digits divide. -/
theorem insert_scaled (V : K → D → Int) (ds : List D) (xs : Terms K)
    (v : D → Int) (q : Int) (hq : q ≠ 0)
    (scale : ∀ d, combination V xs d = q * v d) :
    (∀ j, (row (fun i => gram V ds i j) xs).1 / q = dot v (V j) ds) ∧
    (bilinear (gram V ds) xs xs).1 / (q*q) = dot v v ds := by
  have e : combination V xs = fun d => q * v d := funext scale
  constructor
  · intro j
    unfold gram
    rw [row_dot,e,dot_scale,Int.mul_ediv_cancel_left _ hq]
  · have hh : q*q ≠ 0 := fun h => (Int.mul_eq_zero.mp h).elim hq hq
    rw [bilinear_dot,e,dot_scale,dot_comm v,dot_scale,← Int.mul_assoc,
      Int.mul_ediv_cancel_left _ hh]

/-- Specification. Scan the most significant coordinate first. -/
def lexSign (v : D → Int) : List D → Ordering
  | [] => .eq
  | d :: ds => if v d = 0 then lexSign v ds else if v d < 0 then .lt else .gt

theorem lexSign_eq (v : D → Int) (ds : List D) :
    lexSign v ds = .eq ↔ ∀ d ∈ ds, v d = 0 := by
  induction ds with
  | nil => simp [lexSign]
  | cons d ds ih =>
    rw [lexSign, List.forall_mem_cons]
    by_cases h : v d = 0
    · simp [h,ih]
    rw [ite_eq_right h]
    split <;> simp [h]

theorem lexSign_append (v : D → Int) (ds es : List D) :
    lexSign v (ds ++ es) =
      if lexSign v ds = .eq then lexSign v es else lexSign v ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.cons_append, lexSign]
    by_cases h : v d = 0
    · simpa only [ite_eq_left h] using ih
    simp only [ite_eq_right h]
    split <;> rfl

/-- Inspect stored digits in a single block, counting the actual reads. -/
def inspectBlock (V : K → D → Int) (xs : Terms K) : List D → Ordering × Nat
  | [] => (.eq,0)
  | d :: ds =>
    let e := row (fun i => V i d) xs
    if e.1 = 0 then
      let s := inspectBlock V xs ds
      (s.1, e.2 + s.2)
    else (if e.1 < 0 then .lt else .gt, e.2)

theorem row_digit (V : K → D → Int) (xs : Terms K) (d : D) :
    (row (fun i => V i d) xs).1 = combination V xs d := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [row, combination, ih]

theorem inspect_spec (V : K → D → Int) (xs : Terms K) (ds : List D) :
    (inspectBlock V xs ds).1 = lexSign (combination V xs) ds ∧
    (inspectBlock V xs ds).2 ≤ xs.length * ds.length := by
  induction ds with
  | nil => simp [inspectBlock,lexSign]
  | cons d ds ih =>
    simp only [inspectBlock, row_digit, row_reads, lexSign, List.length_cons, Nat.mul_succ]
    split
    · exact ⟨ih.1,by dsimp only; omega⟩
    exact ⟨rfl, Nat.le_add_left _ _⟩

/-- G b is a previously stored Gram matrix, passed as an indexed array.
No call to dot, gram or combination occurs in this query algorithm. -/
def scan (V : K → D → Int) (cells : B → List D) (G : B → K → K → Int)
    (xs : Terms K) : List B → Ordering × Nat
  | [] => (.eq,0)
  | b :: bs =>
    let r := bilinear (G b) xs xs
    if r.1 = 0 then
      let s := scan V cells G xs bs
      (s.1, r.2 + s.2)
    else
      let t := inspectBlock V xs (cells b)
      (t.1, r.2 + t.2)

theorem scan_correct (V : K → D → Int) (cells : B → List D)
    (G : B → K → K → Int) (xs : Terms K) (bs : List B)
    (valid : ∀ b ∈ bs, G b = gram V (cells b)) :
    (scan V cells G xs bs).1 = lexSign (combination V xs) (bs.flatMap cells) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨h,t⟩ := List.forall_mem_cons.mp valid
    have test : (bilinear (G b) xs xs).1 = 0 ↔ lexSign (combination V xs) (cells b) = .eq := by
      rw [h, block_zero_iff, lexSign_eq]
    rw [List.flatMap_cons,lexSign_append,scan]
    dsimp only
    by_cases q : (bilinear (G b) xs xs).1 = 0
    · rw [ite_eq_left q,ite_eq_left (test.mp q)]
      exact ih t
    rw [ite_eq_right q,ite_eq_right (mt test.mpr q)]
    exact (inspect_spec V xs (cells b)).1

/-- For k terms, r blocks and width w, at most r k² Gram reads plus
w k digit reads in total. This bound does not assume G is correct. -/
theorem scan_reads (V : K → D → Int) (cells : B → List D)
    (G : B → K → K → Int) (xs : Terms K) (bs : List B) (w : Nat)
    (width : ∀ b ∈ bs, (cells b).length ≤ w) :
    (scan V cells G xs bs).2 ≤ bs.length * (xs.length * xs.length) + xs.length * w := by
  induction bs with
  | nil => simp [scan]
  | cons b bs ih =>
    obtain ⟨h,t⟩ := List.forall_mem_cons.mp width
    have bound := ih t
    have last := Nat.le_trans (inspect_spec V xs (cells b)).2 (Nat.mul_le_mul_left xs.length h)
    simp only [scan, bilinear_reads, List.length_cons, Nat.succ_mul]
    split <;> dsimp only <;> omega

/-! Magnitudes of the integer arithmetic. Each bound also applies to
any recursive suffix, bounding the corresponding partial sums. -/

def Bounded (xs : Terms K) (a : Nat) := ∀ t ∈ xs, t.2.natAbs ≤ a

theorem dot_bound (v w : D → Int) (ds : List D) (u : Nat)
    (hv : ∀ d ∈ ds, (v d).natAbs ≤ u) (hw : ∀ d ∈ ds, (w d).natAbs ≤ u) :
    (dot v w ds).natAbs ≤ ds.length * (u*u) := by
  induction ds with
  | nil => simp [dot]
  | cons d ds ih =>
    obtain ⟨h,t⟩ := List.forall_mem_cons.mp hv
    obtain ⟨h',t'⟩ := List.forall_mem_cons.mp hw
    rw [dot,List.length_cons,Nat.succ_mul,Nat.add_comm (_*_)]
    apply Nat.le_trans (Int.natAbs_add_le _ _)
    rw [Int.natAbs_mul]
    exact Nat.add_le_add (Nat.mul_le_mul h h') (ih t t')

theorem row_bound (column : K → Int) (xs : Terms K) (a m : Nat)
    (coeff : Bounded xs a) (bound : ∀ i, (column i).natAbs ≤ m) :
    (row column xs).1.natAbs ≤ xs.length * (a*m) := by
  induction xs with
  | nil => simp [row]
  | cons x xs ih =>
    obtain ⟨i,c⟩ := x
    obtain ⟨h,t⟩ := List.forall_mem_cons.mp coeff
    rw [row,List.length_cons,Nat.succ_mul,Nat.add_comm (_*_)]
    apply Nat.le_trans (Int.natAbs_add_le _ _)
    rw [Int.natAbs_mul]
    exact Nat.add_le_add (Nat.mul_le_mul h (bound i)) (ih t)

theorem bilinear_bound (G : K → K → Int) (xs ys : Terms K) (a m : Nat)
    (cx : Bounded xs a) (cy : Bounded ys a) (bound : ∀ i j, (G i j).natAbs ≤ m) :
    (bilinear G xs ys).1.natAbs ≤ ys.length * (a * (xs.length * (a*m))) := by
  induction ys with
  | nil => simp [bilinear]
  | cons y ys ih =>
    obtain ⟨j,c⟩ := y
    obtain ⟨h,t⟩ := List.forall_mem_cons.mp cy
    rw [bilinear,List.length_cons,Nat.succ_mul,Nat.add_comm (_*_)]
    apply Nat.le_trans (Int.natAbs_add_le _ _)
    rw [Int.natAbs_mul]
    have hr := row_bound (fun i => G i j) xs a m cx (fun i => bound i j)
    exact Nat.add_le_add (Nat.mul_le_mul h hr) (ih t)

/-- For k terms, coefficient bound a, block width w and digit bound u,
the absolute value of the quadratic form is bounded by k² a² w u². -/
theorem quadratic_bound (V : K → D → Int) (ds : List D) (xs : Terms K) (a u : Nat)
    (coeff : Bounded xs a) (digits : ∀ i, ∀ d ∈ ds, (V i d).natAbs ≤ u) :
    (bilinear (gram V ds) xs xs).1.natAbs ≤
      xs.length ^ 2 * a ^ 2 * ds.length * u ^ 2 := by
  have h := bilinear_bound (gram V ds) xs xs a (ds.length * (u*u)) coeff coeff
    (fun i j => dot_bound _ _ _ _ (digits i) (digits j))
  apply Nat.le_trans h
  apply Nat.le_of_eq
  simp only [Nat.pow_two]
  ac_rfl

#print axioms WordGram.quadratic_bound
#print axioms WordGram.block_zero_iff
#print axioms WordGram.insert_scaled
#print axioms WordGram.scan_correct
#print axioms WordGram.scan_reads

end WordGram
