import WordRAM
import WordBudget

/-!
Term t at index k, stored as (label[k], coeff[k]), is prepended to the
prefix of length k. This realizes the right-associated sums of WordGram.
All table columns are addressed, not arithmetic oracles.
-/
namespace WordRAM

open WordGram
variable {b m a u k : Nat} {h : Mem b} {ρ : Env b} {xs : Terms Nat}

def atReg (ρ : Env b) (r : Reg) (z : Int) := (ρ r).val = z

theorem var_read {r : Reg} {z : Int} (e : atReg ρ r z) :
    Eval h ρ (.reg r) z 1 := e ▸ Eval.reg r

theorem zero_read : Eval h ρ .zero (0 : Nat) 1 := .zero

theorem atReg.fit {r : Reg} {z : Int} (e : atReg ρ r z) : Fits b z :=
  e ▸ (ρ r).property

theorem atReg.small {r : Reg} (e : atReg ρ r k) : Small b k := e.fit

theorem Small.down {i : Nat} (e : Small b k) (hi : i ≤ k) :
    Small b i := Nat.lt_of_le_of_lt hi e

theorem saved {r i j : Reg} {t : Nat} {v z : Int}
    (e : atReg ρ r z) (hi : r ≠ i) (hj : r ≠ j) :
    atReg (bind2 ρ i j t v) r z := by
  simpa only [atReg,bind2,bind,ite_eq_right hj,ite_eq_right hi] using e

theorem counter {i j : Reg} {t : Nat} {v : Int} (e : Small b t) (ne : i ≠ j) :
    atReg (bind2 ρ i j t v) i t := by
  simp only [atReg,bind2,bind,ite_eq_right ne,ite_true,decode (nat_fits e)]

theorem accumulator {i j : Reg} {t : Nat} {v : Int} (e : Fits b v) :
    atReg (bind2 ρ i j t v) j v := by
  simp only [atReg,bind2,bind,ite_true,decode e]

inductive Packed (h : Mem b) (m a : Nat) : Terms Nat → Prop where
  | nil : Packed h m a []
  | cons {i : Nat} {z : Int} {xs : Terms Nat}
      (tail : Packed h m a xs) (iok : i < m) (zok : z.natAbs ≤ a)
      (lab : get h .label xs.length 0 0 = i) (coeff : get h .coeff xs.length 0 0 = z) :
      Packed h m a ((i,z)::xs)

theorem Packed.bound (e : Packed h m a xs) : Bounded xs a := by
  induction e with
  | nil => simp [Bounded]
  | cons _ _ hz _ _ ih => exact List.forall_mem_cons.mpr ⟨hz,ih⟩

def key (r : Reg) : Expr := .load .label (.reg r) .zero .zero
def factor (r : Reg) : Expr := .load .coeff (.reg r) .zero .zero

theorem label_eval {r : Reg} {i : Nat} (e : atReg ρ r k)
    (l : get h .label k 0 0 = i) : Eval h ρ (key r) i 4 := by
  rw [← l]
  exact .load (var_read e) zero_read zero_read

theorem factor_eval {r : Reg} {z : Int} (e : atReg ρ r k)
    (l : get h .coeff k 0 0 = z) : Eval h ρ (factor r) z 4 := by
  rw [← l]
  exact .load (var_read e) zero_read zero_read

def mac (i a : Reg) (col : Expr) : Expr := .add (.mul (factor i) col) (.reg a)

def sum (i a : Reg) (col : Expr) : Expr := .fold i a (.reg .terms) (mac i a col)

theorem mac_iter {i j : Reg} (ne : i ≠ j) (col : Expr) (C : Nat)
    (f : Nat → Int) (hs : Small b xs.length) (pack : Packed h m a xs)
    (bound : ∀ i, (f i).natAbs ≤ u)
    (space : Small b (xs.length*(a*u)))
    (read : ∀ t < xs.length, ∀ l < m, get h .label t 0 0 = l →
      ∀ z, Eval h (bind2 ρ i j t z) col (f l) C) :
    Iter h ρ i j (mac i j col) xs.length (row f xs).1 (1+xs.length*(10+C)) := by
  induction pack with
  | nil => simp only [List.length_nil,Nat.zero_mul,Nat.add_zero]; exact .start
  | @cons l z xs prev hi hz lab coeff ih =>
    have le : xs.length ≤ ((l,z)::xs).length := Nat.le_succ _
    have hp := ih (hs.down le) (space.down (Nat.mul_le_mul_right _ le))
      (fun t lt => read t (Nat.lt_of_lt_of_le lt le))
    have r : Fits b (row f xs).1 :=
      space.down (Nat.le_trans (row_bound f xs a u prev.bound bound) (Nat.mul_le_mul_right _ le))
    have s : Fits b (z*f l) := by
      unfold Fits
      rw [Int.natAbs_mul]
      apply space.down
      rw [List.length_cons,Nat.succ_mul]
      exact Nat.le_trans (Nat.mul_le_mul hz (bound l)) (Nat.le_add_left _ _)
    have top : Fits b (z*f l + (row f xs).1) :=
      space.down (row_bound f ((l,z)::xs) a u (Packed.bound (.cons prev hi hz lab coeff)) bound)
    have ct : atReg (bind2 ρ i j xs.length (row f xs).1) i xs.length :=
      counter (hs.down le) ne
    have step := Eval.add (Eval.mul (factor_eval ct coeff)
      (read _ (Nat.lt_succ_self _) l hi lab _) s) (var_read (accumulator r)) top
    rw [List.length_cons, row, Nat.succ_mul,
      show 1+(xs.length*(10+C)+(10+C)) = 1+xs.length*(10+C)+(4+C+1+1+1)+3 by omega]
    exact .step hp (hs.down le) r step

theorem sum_eval {i j : Reg} (ne : i ≠ j) (col : Expr) (C : Nat)
    (f : Nat → Int) (len : atReg ρ .terms xs.length) (pack : Packed h m a xs)
    (bound : ∀ i, (f i).natAbs ≤ u)
    (space : Small b (xs.length*(a*u)))
    (read : ∀ t < xs.length, ∀ l < m, get h .label t 0 0 = l →
      ∀ z, Eval h (bind2 ρ i j t z) col (f l) C) :
    Eval h ρ (sum i j col) (row f xs).1 (4+xs.length*(10+C)) := by
  rw [show 4+xs.length*(10+C) = 1+(1+xs.length*(10+C))+2 by omega]
  exact .fold (var_read len) (mac_iter ne col C f len.small pack bound space read)

def digitCol : Expr := .load .digit (.reg .blk) (key .ti) (.reg .dig)
def digitRow : Expr := sum .ti .inner digitCol

theorem digit_eval {r d : Nat} {V : Nat → Int}
    (len : atReg ρ .terms xs.length) (blk : atReg ρ .blk r)
    (dig : atReg ρ .dig d) (pack : Packed h m a xs)
    (bound : ∀ i, (V i).natAbs ≤ u)
    (space : Small b (xs.length*(a*u)))
    (ok : ∀ l < m, get h .digit r l d = V l) :
    Eval h ρ digitRow (row V xs).1 (4+xs.length*17) := by
  refine sum_eval (by decide) digitCol 7 V len pack bound space ?_
  intro t _ l il lab z
  rw [← ok l il]
  exact .load (var_read (saved blk (by decide) (by decide)))
    (label_eval (counter (len.small.down (by omega)) (by decide)) lab)
    (var_read (saved dig (by decide) (by decide)))

def gramCol (y : Expr) : Expr := .load .gram (.reg .blk) (key .ti) y
def gramRow (y : Expr) : Expr := sum .ti .inner (gramCol y)
def quadratic : Expr := sum .tj .outer (gramRow (key .tj))

theorem gram_eval {r j : Nat} {G : Nat → Nat → Int} {y : Expr} {c : Nat}
    (len : atReg ρ .terms xs.length) (blk : atReg ρ .blk r)
    (pack : Packed h m a xs) (bound : ∀ i, (G i j).natAbs ≤ u)
    (space : Small b (xs.length*(a*u)))
    (ok : ∀ l < m, get h .gram r l j = G l j)
    (ey : ∀ t z, Eval h (bind2 ρ .ti .inner t z) y j c) :
    Eval h ρ (gramRow y) (row (fun i => G i j) xs).1 (4+xs.length*(10+(6+c))) := by
  refine sum_eval (by decide) (gramCol y) (6+c) _ len pack bound space ?_
  intro t lt l il lab z
  rw [← ok l il,show 6+c = 1+4+c+1 by omega]
  exact .load (var_read (saved blk (by decide) (by decide)))
    (label_eval (counter (len.small.down (Nat.le_of_lt lt)) (by decide)) lab) (ey t z)

def quadCost (k : Nat) := 4+k*(10+(4+k*20))

theorem quad_eval {r : Nat} {G : Nat → Nat → Int}
    (len : atReg ρ .terms xs.length) (blk : atReg ρ .blk r)
    (pack : Packed h m a xs) (bound : ∀ i j, (G i j).natAbs ≤ u)
    (space : Small b (xs.length*(a*u)))
    (space' : Small b (xs.length*(a*(xs.length*(a*u)))))
    (ok : ∀ l < m, ∀ j < m, get h .gram r l j = G l j) :
    Eval h ρ quadratic (bilinear G xs xs).1 (quadCost xs.length) := by
  let f := fun j => (row (fun i => G i j) xs).1
  have agree (ys : Terms Nat) : (bilinear G xs ys).1 = (row f ys).1 := by
    induction ys with
    | nil => rfl
    | cons t ts ih => rw [bilinear,row,ih]
  rw [agree]
  refine sum_eval (by decide) _ (4+xs.length*20) f len pack
    (fun j => row_bound _ _ _ _ pack.bound (fun i => bound i j)) space' ?_
  intro t lt j ij lab z
  refine gram_eval (ρ := bind2 ρ .tj .outer t z) (j := j) (G := G) (c := 4) (saved len (by decide) (by decide)) (saved blk (by decide) (by decide))
    pack (fun i => bound i j) space (fun l il => ok l il j ij) ?_
  intro s v
  exact label_eval (saved (counter (len.small.down (Nat.le_of_lt lt)) (by decide))
    (by decide) (by decide)) lab

#print axioms quad_eval
end WordRAM
