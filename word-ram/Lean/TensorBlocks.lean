import TensorForms

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Actual recursive block layout.  At height h+1 the least significant
base-d or base-b digit is the block index.  Products are shared, not
re-evaluated in each output formula.  The scalar bilinear identity alone
suffices at every height: fix one inner subindex, then interchange sums.
-/
namespace TensorBlocks
open Lean.Grind TensorTape TensorForms ParityBridge
attribute [local instance] Semiring.natCast Ring.intCast

abbrev Cell := Nat × Nat
abbrev Slot := Bool × Cell
abbrev Data (F : Type) := Slot → F

def grid (m n : Nat) : List Cell :=
  (List.range m).flatMap fun i => (List.range n).map fun j => (i,j)

theorem grid_mem {m n : Nat} {x : Cell} : x ∈ grid m n ↔ x.1 < m ∧ x.2 < n := by
  rcases x with ⟨i,j⟩
  simp [grid]

theorem grid_length (m n : Nat) : (grid m n).length = m*n := by
  have gen (xs : List Nat) :
      (xs.flatMap fun i => (List.range n).map fun j => (i,j)).length = xs.length*n := by
    induction xs with
    | nil => simp
    | cons i is ih => simp [ih,Nat.succ_mul,Nat.add_comm]
  simpa only [List.length_range,grid] using gen (List.range m)

structure Table where
  d : Nat
  b : Nat
  r : Nat
  cap : Nat
  L : Nat
  src : Bool → Nat → Cell → Signed cap
  dst : Cell → Nat → Signed cap
  wide : 1 < d
  thin : 0 < b
  le : b ≤ d

variable {F : Type} [Field F] (t : Table)

def rows (s : Bool) := if s then t.b else t.d
def cols (s : Bool) := if s then t.d else t.b

def inputs (h : Nat) : List Slot :=
  (grid (t.d^h) (t.b^h)).map (fun ij => (false,ij)) ++
  (grid (t.b^h) (t.d^h)).map (fun ij => (true,ij))

def outputs (h : Nat) : List Cell := grid (t.d^h) (t.d^h)

theorem input_mem {h : Nat} {x : Slot} :
    x ∈ inputs t h ↔ x.2.1 < rows t x.1 ^ h ∧ x.2.2 < cols t x.1 ^ h := by
  rcases x with ⟨s,i,j⟩
  cases s <;> simp [inputs,rows,cols,grid_mem]

def block (s : Bool) := grid (rows t s) (cols t s)
def combine (x : Slot) (ij : Cell) : Slot :=
  (x.1,rows t x.1*x.2.1+ij.1,cols t x.1*x.2.2+ij.2)

theorem digit_lt {d i u h : Nat} (hi : i < d^h) (hu : u < d) :
    d*i+u < d^(h+1) := by
  rw [Nat.pow_succ,Nat.mul_comm (d^h)]
  have := Nat.mul_le_mul_left d (show i+1 ≤ d^h from hi)
  rw [Nat.mul_succ] at this
  omega

theorem combine_mem {h : Nat} {x : Slot} (hx : x ∈ inputs t h)
    {ij : Cell} (hi : ij ∈ block t x.1) : combine t x ij ∈ inputs t (h+1) := by
  rw [input_mem] at hx ⊢
  obtain ⟨a,b⟩ := grid_mem.mp hi
  exact ⟨digit_lt hx.1 a,digit_lt hx.2 b⟩

def product (n : Nat) (a : Data F) (z : Cell) :=
  lin (List.range n) (fun k => a (false,z.1,k) * a (true,k,z.2))

def linear (k : Nat) (s : Bool) (a : Data F) :=
  lin (block t s) (fun i => value t.L (t.src s k i) * a (s,i))

/-- Finite scalar identity, not an assumption about a matrix algorithm. -/
structure Valid (F : Type) [Field F] : Prop where
  nz : (t.L:F) ≠ 0
  eqn : ∀ z ∈ grid t.d t.d, ∀ a : Data F,
    lin (List.range t.r) (fun k => value t.L (t.dst z k) *
      (linear t k false a * linear t k true a)) = product t.b a z

def pre (k : Nat) (a : Data F) (x : Slot) :=
  lin (block t x.1) (fun i => value t.L (t.src x.1 k i) * a (combine t x i))

def head (z : Cell) : Cell := (z.1%t.d,z.2%t.d)
def tail (z : Cell) : Cell := (z.1/t.d,z.2/t.d)

def post (b : Nat × Cell → F) (z : Cell) :=
  lin (List.range t.r) (fun k => value t.L (t.dst (head t z) k) * b (k,tail t z))

theorem split_sum (f : Nat → F) (m d : Nat) :
    lin (List.range (m*d)) f =
      lin (List.range m) (fun i => lin (List.range d) (fun j => f (d*i+j))) := by
  induction m with
  | zero => rw [Nat.zero_mul]; rfl
  | succ m ih =>
    rw [Nat.succ_mul,List.range_add,lin_append,ih,List.range_succ,lin_append]
    rw [Nat.mul_comm m d]
    simp [lin,Function.comp_def,Semiring.add_zero]

def slice (a : Data F) (z : Cell) (u : Nat) (i : Slot) :=
  let sub := if i.1 then (true,u,(tail t z).2) else (false,(tail t z).1,u)
  a (combine t sub i.2)

omit [Field F] in
theorem head_mem (z : Cell) : head t z ∈ grid t.d t.d :=
  grid_mem.mpr ⟨Nat.mod_lt _ (by have := t.wide;omega),Nat.mod_lt _ (by have := t.wide;omega)⟩

omit [Field F] in
theorem tail_mem {z : Cell} {h : Nat} (hz : z ∈ outputs t (h+1)) :
    tail t z ∈ outputs t h := by
  obtain ⟨i,j⟩ := grid_mem.mp hz
  rw [Nat.pow_succ,Nat.mul_comm] at i j
  exact grid_mem.mpr ⟨Nat.div_lt_of_lt_mul i,Nat.div_lt_of_lt_mul j⟩

theorem tensor (v : Valid t F) (a : Data F) (h : Nat) (z : Cell) :
    post t (fun p => product (t.b^h) (pre t p.1 a) p.2) z = product (t.b^(h+1)) a z := by
  unfold post product
  simp only [←lin_left]
  rw [swap_lin,Nat.pow_succ,split_sum]
  apply congr_lin
  intro u _
  change lin (List.range t.r) (fun k => value t.L (t.dst (head t z) k) *
    (linear t k false (slice t a z u) * linear t k true (slice t a z u))) = _
  rw [v.eqn _ (head_mem t z)]
  simp only [product,slice,combine,head,tail,rows,cols,Bool.false_eq_true,if_false,if_true,Nat.div_add_mod]

def before (h k : Nat) : Circuit Slot Slot :=
  tabulate (inputs t h) (fun x => form t.L (t.src x.1 k) (combine t x) (block t x.1))

def after (h : Nat) : Circuit (Nat × Cell) Cell :=
  tabulate (outputs t (h+1)) (fun z =>
    form t.L (t.dst (head t z)) (fun k => (k,tail t z)) (List.range t.r))

def leaf : Circuit Slot Cell :=
  rewire (bin (var (false,0,0)) (var (true,0,0)) .times) (fun _ => ())

def build : Nat → Circuit Slot Cell
  | 0 => leaf
  | h+1 => TensorTape.seq (gather (fun k => TensorTape.seq (before t h k) (build h))
      (List.range t.r)) (after t h)

variable [DecidableEq F]

theorem before_ok (v : Valid t F) (h k : Nat) :
    Realizes (before t h k) (fun x => x ∈ inputs t (h+1)) (fun x => x ∈ inputs t h)
      (pre t k (F:=F)) :=
  tabulate_ok _ _ (fun i a => pre t k a i) (fun _ hi =>
    form_ok v.nz _ _ _ (fun _ hj => combine_mem t hi hj))

theorem after_ok (v : Valid t F) (h : Nat) :
    Realizes (after t h) (fun x => x.1 ∈ List.range t.r ∧ x.2 ∈ outputs t h)
      (fun x => x ∈ outputs t (h+1)) (post t (F:=F)) :=
  tabulate_ok _ _ (fun i a => post t a i) (fun _ hi =>
    form_ok v.nz _ _ _ (fun _ hj => ⟨hj,tail_mem t hi⟩))

theorem leaf_ok :
    Realizes leaf (fun x => x ∈ inputs t 0) (fun z => z ∈ outputs t 0)
      (product (F:=F) (t.b^0)) := by
  have h := mul_ok (F:=F) (var_ok (D:=fun x => x ∈ inputs t 0)
    (i:=(false,0,0)) (by simp [input_mem])) (var_ok (i:=(true,0,0)) (by simp [input_mem]))
  intro s k m a live
  obtain ⟨l,u,w⟩ := h s k m a live
  refine ⟨l,u,?_⟩
  rintro ⟨i,j⟩ ij
  simp only [outputs,grid_mem,Nat.pow_zero] at ij
  have hi : i = 0 := by omega
  have hj : j = 0 := by omega
  subst i j
  simp only [product,Nat.pow_zero,List.range_succ,List.range_zero,List.nil_append,lin,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Semiring.add_zero]
  exact w () trivial

theorem correct (v : Valid t F) (h : Nat) :
    Realizes (build t h) (fun x => x ∈ inputs t h) (fun z => z ∈ outputs t h)
      (product (F:=F) (t.b^h)) := by
  induction h with
  | zero => exact leaf_ok t
  | succ h ih =>
    have shared := gather_ok (List.range t.r)
      (fun k => TensorTape.seq (before t h k) (build t h))
      (fun x => x ∈ inputs t (h+1)) (fun z => z ∈ outputs t h)
      (fun k a => product (t.b^h) (pre t k a))
      (fun k _ => (before_ok t v h k).seq ih)
    have close := shared.seq (after_ok t v h)
    have e : (fun a : Data F => post t (fun p => product (t.b^h) (pre t p.1 a) p.2)) =
        product (t.b^(h+1)) := by
      funext a z
      exact tensor t v a h z
    rw [e] at close
    exact close

#print axioms grid_mem
#print axioms grid_length
#print axioms input_mem
#print axioms digit_lt
#print axioms combine_mem
#print axioms split_sum
#print axioms head_mem
#print axioms tail_mem
#print axioms tensor
#print axioms before_ok
#print axioms after_ok
#print axioms leaf_ok
#print axioms correct
end TensorBlocks
