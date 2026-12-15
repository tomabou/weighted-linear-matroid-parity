import RollModes
import TensorBlocks
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Actual finite scalar circuits and a compatible digit layout.
The least significant pair of row/column digits is the first tape
mode; this is the same block convention as TensorBlocks.combine. -/
namespace RollBlocks
open Lean.Grind TensorTape TensorForms TensorBlocks RollScalar RollModes ParityBridge
open RollLayer (address)
attribute [local instance] Semiring.natCast Ring.intCast
variable {F : Type} [Field F] [DecidableEq F]

def digit (m : Nat) (x : Cell) := x.1*m+x.2
def unpack (m i : Nat) : Cell := (i/m,i%m)
def addr (a b : Nat) : Nat → Cell → Nat
  | 0,_ => 0
  | h+1,x => digit b (x.1%a,x.2%b)*(a*b)^h + addr a b h (x.1/a,x.2/b)

theorem undigit {m : Nat} {x : Cell} (hx : x.2 < m) :
    unpack m (digit m x) = x := by
  have hp : 0<m := by omega
  simp only [unpack,digit,Nat.mul_comm x.1 m,Nat.mul_add_div hp,
    Nat.div_eq_of_lt hx,Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt hx]

theorem block_addr (a b h : Nat) (x : Cell) (pa : 0<a) (pb : 0<b) :
    addr a b h x < (a*b)^h := by
  induction h generalizing x with
  | zero => simp [addr]
  | succ h ih =>
    rw [addr,Nat.pow_succ']
    exact address (address (Nat.mod_lt _ pa) (Nat.mod_lt _ pb)) (ih _)

theorem split_addr {a b : Nat} (h : Nat) (x i : Cell) (hi : i ∈ grid a b) :
    addr a b (h+1) (a*x.1+i.1,b*x.2+i.2) =
      digit b i*(a*b)^h + addr a b h x := by
  obtain ⟨l,r⟩ := grid_mem.mp hi
  have pa : 0<a := by omega
  have pb : 0<b := by omega
  simp only [addr,Nat.mul_add_div pa,Nat.mul_add_div pb,Nat.mul_add_mod,Nat.div_eq_of_lt l,
    Nat.div_eq_of_lt r,Nat.mod_eq_of_lt l,Nat.mod_eq_of_lt r,Nat.add_zero]

variable (t : Table)
def area := t.d*t.b
def square := t.d*t.d
def atInput (h : Nat) (x : Slot) := addr (rows t x.1) (cols t x.1) h x.2
def atOutput (h : Nat) (x : Cell) := addr t.d t.d h x

theorem rowPos (s : Bool) : 0 < rows t s := by
  have := t.thin
  have := t.wide
  cases s <;> simp [rows] <;> omega

theorem colPos (s : Bool) : 0 < cols t s := by
  have := t.thin
  have := t.wide
  cases s <;> simp [cols] <;> omega

theorem areaPos : 0 < area t :=
  Nat.mul_pos (Nat.lt_trans (by decide : 0<1) t.wide) t.thin

theorem squarePos : 0 < square t :=
  Nat.mul_pos (Nat.lt_trans (by decide : 0<1) t.wide) (Nat.lt_trans (by decide : 0<1) t.wide)

theorem side (s : Bool) : rows t s * cols t s = area t := by
  cases s <;> simp [rows,cols,area,Nat.mul_comm]

theorem inputBound (h : Nat) (x : Slot) : atInput t h x < (area t)^h := by
  rw [←side t x.1]
  exact block_addr _ _ _ _ (rowPos _ _) (colPos _ _)

theorem outputBound (h : Nat) (x : Cell) : atOutput t h x < (square t)^h :=
  block_addr _ _ _ _ (Nat.lt_trans (by decide : 0<1) t.wide) (Nat.lt_trans (by decide : 0<1) t.wide)

theorem chunk {s : Bool} {i : Cell} (h : Nat) (x : Cell) (hi : i ∈ block t s) :
    atInput t (h+1) (combine t (s,x) i) =
      digit (cols t s) i*(area t)^h + atInput t h (s,x) := by
  rw [←side t s]
  exact split_addr h x i hi

theorem unchunk (h : Nat) (z : Cell) : atOutput t (h+1) z =
    digit t.d (head t z)*(square t)^h + atOutput t h (tail t z) := rfl

def beforeMap (s : Bool) (v : Nat → F) (k : Nat) :=
  lin (block t s) (fun i => value t.L (t.src s k i) * v (digit (cols t s) i))
def beforeCode (s : Bool) : Map := tabulate (List.range t.r)
  (fun k => form t.L (t.src s k) (digit (cols t s)) (block t s))

def afterMap (v : Nat → F) (j : Nat) :=
  lin (List.range t.r) (fun k => value t.L (t.dst (unpack t.d j) k) * v k)
def afterCode : Map := tabulate (List.range (square t))
  (fun j => form t.L (t.dst (unpack t.d j)) id (List.range t.r))

theorem before_ok (ok : Valid t F) (s : Bool) :
    Law (area t) t.r (beforeCode t s) (beforeMap t s (F:=F)) := by
  have h (i : Cell) (hi : i ∈ block t s) : digit (cols t s) i < area t := by
    rw [←side t s]
    exact address (grid_mem.mp hi).1 (grid_mem.mp hi).2
  have z := tabulate_ok (D:=fun i => i<area t) (List.range t.r)
    (fun k => form t.L (t.src s k) (digit (cols t s)) (block t s))
    (fun k v => beforeMap t s v k) (fun k _ => form_ok ok.nz _ _ _ h)
  simpa only [Law,beforeCode,List.mem_range] using z

theorem after_ok (ok : Valid t F) :
    Law t.r (square t) (afterCode t) (afterMap t (F:=F)) := by
  have z := tabulate_ok (D:=fun i => i<t.r) (List.range (square t))
    (fun j => form t.L (t.dst (unpack t.d j)) id (List.range t.r))
    (fun j v => afterMap t v j) (fun _ _ => form_ok ok.nz _ _ _ (fun _ hx => List.mem_range.mp hx))
  simpa only [Law,afterCode,List.mem_range] using z

omit [DecidableEq F] in
theorem postLinear : RollModes.Linear (afterMap t (F:=F)) :=
  sum_linear (List.range t.r) (fun j k => value t.L (t.dst (unpack t.d j) k))

#print axioms split_addr
#print axioms before_ok
#print axioms after_ok
#print axioms postLinear
end RollBlocks
