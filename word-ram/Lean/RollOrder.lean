import RollPermute
import RollBlocks
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Pure address invariant: h low digits of each coordinate remain in
row-major order; the w high pairs are already in the target order.
Moving the current leading column digit, then the row digit, to the
front adds exactly one pair to the interleaved prefix.
-/
namespace RollOrder
open RollDigit RollBlocks

def lead (a b h w i j : Nat) := addr a b w (i/a^h,j/b^h)
def pack (a b h w i j : Nat) := (lead a b h w i j*a^h+i%a^h)*b^h+j%b^h

def colP (a b h w : Nat) := (a*b)^w * a^(h+1)
def rowP (a b _h w : Nat) := b * (a*b)^w
def colI (a b h w i j : Nat) := lead a b (h+1) w i j * a^(h+1) + i%a^(h+1)
def rowI (a b h w i j : Nat) := (j/b^h%b) * (a*b)^w + lead a b (h+1) w i j
def low (a b h i j : Nat) := i%a^h*b^h+j%b^h

variable {a b h w i j : Nat}

theorem start (hi : i<a^h) (hj : j<b^h) :
    pack a b h 0 i j = i*b^h+j := by
  simp only [pack,lead,addr,Nat.zero_mul,Nat.zero_add,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj]

theorem finish (a b h i j : Nat) : pack a b 0 h i j = addr a b h (i,j) := by
  simp [pack,lead,Nat.mod_one]

theorem bounded (pa : 0<a) (pb : 0<b) (h w i j : Nat) :
    lead a b h w i j < (a*b)^w :=
  block_addr _ _ _ _ pa pb

theorem advance (a b h w i j : Nat) :
    lead a b h (w+1) i j =
      (i/a^h%a*b+j/b^h%b)*(a*b)^w+lead a b (h+1) w i j := by
  simp only [lead,addr,digit,Nat.div_div_eq_div_mul,Nat.pow_succ]

theorem pcol (pa : 0<a) (pb : 0<b) (h w : Nat) : 0 < colP a b h w :=
  Nat.mul_pos (Nat.pow_pos (Nat.mul_pos pa pb)) (Nat.pow_pos pa)
theorem prow (pa : 0<a) (pb : 0<b) (h w : Nat) : 0 < rowP a b h w :=
  Nat.mul_pos pb (Nat.pow_pos (Nat.mul_pos pa pb))
theorem col (pa : 0<a) (pb : 0<b) (h w i j : Nat) : colI a b h w i j < colP a b h w :=
  RollLayer.address (bounded pa pb _ _ _ _) (Nat.mod_lt _ (Nat.pow_pos pa))
theorem row (pa : 0<a) (pb : 0<b) (h w i j : Nat) : rowI a b h w i j < rowP a b h w :=
  RollLayer.address (Nat.mod_lt _ pb) (bounded pa pb _ _ _ _)
theorem small (pa : 0<a) (pb : 0<b) (h i j : Nat) : low a b h i j < (a*b)^h := by
  rw [Nat.mul_pow]
  exact RollLayer.address (Nat.mod_lt _ (Nat.pow_pos pa)) (Nat.mod_lt _ (Nat.pow_pos pb))

theorem colSpan (a b h w : Nat) :
    span (colP a b h w) b (b^h) = (a*b)^(h+1+w) := by
  rw [span,colP,Nat.pow_add (a*b) (h+1) w,Nat.mul_pow a b (h+1),Nat.pow_succ b h]
  simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem rowSpan (a b h w : Nat) :
    span (rowP a b h w) a ((a*b)^h) = (a*b)^(h+1+w) := by
  rw [span,rowP,Nat.pow_add,Nat.pow_succ]
  simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem first (a b h w i j : Nat) :
    pack a b (h+1) w i j = flat b (b^h) (colI a b h w i j) (j/b^h%b) (j%b^h) := by
  change colI a b h w i j * b^(h+1) + j%b^(h+1) = _
  rw [flat,Nat.pow_succ,Nat.mod_mul]
  simp only [Nat.mul_assoc,Nat.mul_comm,Nat.add_assoc,Nat.add_comm]

theorem middle (a b h w i j : Nat) :
    flat (colP a b h w) (b^h) (j/b^h%b) (colI a b h w i j) (j%b^h) =
      flat a ((a*b)^h) (rowI a b h w i j) (i/a^h%a) (low a b h i j) := by
  simp only [flat,colP,colI,rowI,low,Nat.pow_succ,Nat.mod_mul,Nat.mul_pow a b h]
  simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem last (a b h w i j : Nat) :
    flat (rowP a b h w) ((a*b)^h) (i/a^h%a) (rowI a b h w i j) (low a b h i j) =
      pack a b h (w+1) i j := by
  simp only [flat,rowP,rowI,low,pack,advance,Nat.mul_pow a b h]
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,
    Nat.add_assoc,Nat.add_comm]

#print axioms first
#print axioms middle
#print axioms last
end RollOrder
