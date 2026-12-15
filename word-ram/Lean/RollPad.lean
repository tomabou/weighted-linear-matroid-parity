import RollTensor
import TensorKernel
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
The physical two-stream layout is a finite bijection, not a supplied
factorization of either input.  Strip the first mode, decode the trailing
modes, and put the first row/column digits back at the *low* end.
The stream is an ordinary total function; no choice or search is used.
-/
namespace RollPad
open Lean.Grind TensorBlocks RollBlocks RollTensor TensorKernel
attribute [local instance] Semiring.natCast Ring.intCast

def cell (a b : Nat) : Nat → Nat → Cell
  | 0, _ => (0,0)
  | h+1, i =>
    let len := (a*b)^h
    let x := cell a b h (i%len)
    let y := unpack b (i/len)
    (a*x.1+y.1,b*x.2+y.2)

variable {a b h i : Nat} {x : Cell}

theorem join (b i : Nat) : digit b (unpack b i) = i := by
  unfold digit unpack
  exact (Nat.mul_comm (i/b) b ▸ Nat.div_add_mod i b)

theorem unpack_mem (pb : 0<b) (hi : i < a*b) : unpack b i ∈ grid a b := by
  rw [Nat.mul_comm] at hi
  exact grid_mem.mpr ⟨Nat.div_lt_of_lt_mul hi,Nat.mod_lt _ pb⟩

theorem cell_mem (pa : 0<a) (pb : 0<b) (hi : i < (a*b)^h) :
    cell a b h i ∈ grid (a^h) (b^h) := by
  induction h generalizing i with
  | zero => simp [cell,grid_mem]
  | succ h ih =>
    rw [Nat.pow_succ] at hi
    have l := grid_mem.mp (ih (Nat.mod_lt i (Nat.pow_pos (Nat.mul_pos pa pb))))
    have r := grid_mem.mp (unpack_mem pb (Nat.div_lt_of_lt_mul hi))
    exact grid_mem.mpr ⟨digit_lt l.1 r.1,digit_lt l.2 r.2⟩

theorem addr_cell (pa : 0<a) (pb : 0<b) (hi : i < (a*b)^h) :
    addr a b h (cell a b h i) = i := by
  induction h generalizing i with
  | zero => simp [addr] at *;omega
  | succ h ih =>
    rw [Nat.pow_succ] at hi
    have l := ih (Nat.mod_lt i (Nat.pow_pos (Nat.mul_pos pa pb)))
    have r := unpack_mem pb (Nat.div_lt_of_lt_mul hi)
    rw [cell]
    rw [split_addr h _ _ r,join,l,Nat.mul_comm,Nat.div_add_mod]

theorem cell_addr (pa : 0<a) (pb : 0<b) (hx : x ∈ grid (a^h) (b^h)) :
    cell a b h (addr a b h x) = x := by
  induction h generalizing x with
  | zero =>
    simp only [grid_mem,Nat.pow_zero] at hx
    exact Prod.ext (by change 0=x.1;omega) (by change 0=x.2;omega)
  | succ h ih =>
    rw [grid_mem,Nat.pow_succ',Nat.pow_succ'] at hx
    have step := ih (x:=(x.1/a,x.2/b))
      (grid_mem.mpr ⟨Nat.div_lt_of_lt_mul hx.1,Nat.div_lt_of_lt_mul hx.2⟩)
    have m := block_addr a b h (x.1/a,x.2/b) pa pb
    have headOk := undigit (m:=b) (x:=(x.1%a,x.2%b)) (Nat.mod_lt _ pb)
    rw [addr,cell]
    rw [Nat.mul_comm (digit b (x.1%a,x.2%b)),Nat.mul_add_mod,Nat.mod_eq_of_lt m,
      step,Nat.mul_add_div (Nat.pow_pos (Nat.mul_pos pa pb)),Nat.div_eq_of_lt m,
      Nat.add_zero,headOk]
    exact Prod.ext (Nat.div_add_mod _ _) (Nat.div_add_mod _ _)

/-- An equivalence without a cardinality argument. -/
theorem layout (pa : 0<a) (pb : 0<b) (h : Nat) :
    (∀ x ∈ grid (a^h) (b^h), addr a b h x < (a*b)^h ∧ cell a b h (addr a b h x) = x) ∧
    (∀ i, i < (a*b)^h → cell a b h i ∈ grid (a^h) (b^h) ∧ addr a b h (cell a b h i) = i) :=
  ⟨fun x hx => ⟨block_addr _ _ _ x pa pb,cell_addr pa pb hx⟩,
   fun _ hi => ⟨cell_mem pa pb hi,addr_cell pa pb hi⟩⟩

variable {F : Type} (t : Table)

def pack (h : Nat) (v : Data F) : Pair F :=
  fun s i => v (s,cell (rows t s) (cols t s) h i)

theorem packed (h : Nat) (v : Data F) : Packed t h (pack t h v) v := by
  intro x hx
  have small : x.2 ∈ grid (rows t x.1 ^ h) (cols t x.1 ^ h) :=
    grid_mem.mpr ((input_mem t).mp hx)
  unfold pack atInput
  rw [cell_addr (rowPos t _) (colPos t _) small]

variable [Field F]

def stream (h m b n : Nat) (v : Data F) : Pair F := pack t h (padded v m b n)

theorem stream_ok (h m b n : Nat) (v : Data F) :
    Packed t h (stream t h m b n v) (padded v m b n) :=
  packed t _ _

theorem multiply [DecidableEq F] (ok : Valid t F) {h m b n : Nat}
    (hm : m ≤ t.d^h) (hb : b ≤ t.b^h) (hn : n ≤ t.d^h)
    (v : Data F) {z : Cell} (hz : z ∈ grid m n) :
    image t h (stream t h m b n v) (atOutput t h z) = product b v z := by
  have lim := grid_mem.mp hz
  have out : z ∈ outputs t h := grid_mem.mpr
    ⟨Nat.lt_of_lt_of_le lim.1 hm,Nat.lt_of_lt_of_le lim.2 hn⟩
  exact (product_ok t ok h (stream_ok t h m b n v) out).trans (pad_eq v hb hz)

#print axioms join
#print axioms unpack_mem
#print axioms cell_mem
#print axioms addr_cell
#print axioms cell_addr
#print axioms layout
#print axioms packed
#print axioms stream_ok
#print axioms multiply
end RollPad
