import TensorChoose

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Uniformity over all fields, at each dimension.  The hypotheses are only
finite integer coefficient tables and their rank/shape bounds.  No
field-dependent program or price is passed to the theorem.
-/
namespace TensorUniform
open Lean.Grind TensorTape TensorForms TensorBlocks TensorKernel TensorCertificate
  TensorTotal TensorChoose FiveBoundTensor ParityCode ParityRectRun
attribute [local instance] Semiring.natCast Ring.intCast

def Prime (p : Nat) : Prop := 1 < p ∧ ∀ i j : Nat, i*j = p → i = 1 ∨ j = 1

variable {F P : Type} [Field F] {q e p : Nat} {w : Nat → Nat}

theorem prime_factor {L : Nat} (pos : 0 < L) (zero : (L:F)=0) :
    ∃ p : Nat, Prime p ∧ p ∣ L ∧ (p:F)=0 := by
  induction L using Nat.strongRecOn with
  | ind L ih =>
    have gt : 1 < L := by
      by_cases u : L = 1
      · subst L
        rw [Semiring.natCast_one] at zero
        exact (Field.zero_ne_one zero.symm).elim
      omega
    by_cases ht : ∀ i j : Nat, i*j = L → i=1 ∨ j=1
    · exact ⟨L,⟨gt,ht⟩,Nat.dvd_refl _,zero⟩
    have existsPair : ∃ i j : Nat, i*j=L ∧ i≠1 ∧ j≠1 := by
      apply Classical.byContradiction
      intro miss
      exact ht (by intros; grind)
    obtain ⟨i,j,mul,mi,mj⟩ := existsPair
    have ii : 1 < i := by
      by_cases z : i=0
      · simp [z] at mul; omega
      omega
    have jj : 1 < j := by
      by_cases z : j=0
      · simp [z] at mul; omega
      omega
    have li : i < L := by
      rw [←mul]
      exact Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.mul_one i).symm) (Nat.mul_lt_mul_of_pos_left jj (by omega))
    have lj : j < L := by
      rw [←mul]
      exact Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.one_mul j).symm) (Nat.mul_lt_mul_of_pos_right ii (by omega))
    by_cases zi : (i:F)=0
    · obtain ⟨p,pr,dv,zp⟩ := ih i li (by omega) zi
      exact ⟨p,pr,Nat.dvd_trans dv ⟨j,mul.symm⟩,zp⟩
    rw [←mul,Semiring.natCast_mul] at zero
    have zj : (j:F)=0 := by
      have cc := Field.inv_mul_cancel zi
      rw [←Semiring.one_mul (j:F),←cc,Semiring.mul_assoc,zero,Semiring.mul_zero]
    obtain ⟨p,pr,dv,zp⟩ := ih j lj (by omega) zj
    exact ⟨p,pr,Nat.dvd_trans dv ⟨i,mul.symm.trans (Nat.mul_comm _ _)⟩,zp⟩

/-- w is the physical bound on the middle dimension of the multiplication. -/
structure Branch (q e : Nat) (w : Nat → Nat) (p : Nat) where
  tab : Table
  size : 2^q ≤ tab.d
  rank : tab.r^q ≤ tab.d^e
  fits : ∀ n, 0 < n → w n ≤ tab.b ^ depth tab.d n
  cert : Certificate tab p
  denom : 0 < tab.L
  unit : 0 < p → tab.L = 1

structure Alt (q e : Nat) (w : Nat → Nat) where
  char : Nat
  positive : 0 < char
  branch : Branch q e w char

structure Family (q e : Nat) (w : Nat → Nat) where
  positive : 0 < q
  room : 2*q+1 ≤ e
  default : Branch q e w 0
  other : List (Alt q e w)
  cover : ∀ p, Prime p → p ∣ default.tab.L → ∃ b ∈ other, b.char = p

def node (b : Branch q e w p) (m u n N : Nat) :=
  lift (mult b.tab (depth b.tab.d N) m u n)

def merge (b : Branch q e w 0) (m u n N : Nat) :
    List (Alt q e w) → Plan Slot Cell
  | [] => node b m u n N
  | c::cs => choose c.char (grid m n) (node c.branch m u n N) (merge b m u n N cs)

def coeffNode (b : Branch q e w p) := coeff b.tab.d (overhead b.tab) e

def coeffMerge (b : Branch q e w 0) : List (Alt q e w) → Nat
  | [] => coeffNode b
  | c::cs => 2*(2*(coeffNode c.branch+coeffMerge b cs)+(2*c.char+5))

def plan (a : Family q e w) (m u n N : Nat) := merge a.default m u n N a.other
def fee (a : Family q e w) (N : Nat) := 3*(plan a N (w N) N N).fee
def constant (a : Family q e w) := 3*coeffMerge a.default a.other

theorem sum_rate {x y c d N : Nat} (hx : x^q ≤ c^q*N^e) (hy : y^q ≤ d^q*N^e) :
    (x+y)^q ≤ (2*(c+d))^q*N^e := by
  have scale {x : Nat} (h : x^q ≤ (c+d)^q*N^e) :
      (2*x)^q ≤ (2*(c+d))^q*N^e := by
    rw [Nat.mul_pow,Nat.mul_pow 2 (c+d),Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ h
  by_cases h : x≤y
  · exact Nat.le_trans (Nat.pow_le_pow_left (show x+y ≤ 2*y by omega) q)
      (scale (Nat.le_trans hy (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_add_left _ _) q))))
  exact Nat.le_trans (Nat.pow_le_pow_left (show x+y ≤ 2*x by omega) q)
    (scale (Nat.le_trans hx (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_add_right _ _) q))))

variable {N m u n : Nat}

theorem node_bound (b : Branch q e w p) (hq : 0 < q) (room : 2*q+1 ≤ e) (hn : 0 < N) :
    (node b m u n N).fee^q ≤ (coeffNode b)^q*N^e :=
  TensorKernel.bound b.tab hq b.size room b.rank hn m u n

theorem merge_bound (b : Branch q e w 0) (cs : List (Alt q e w))
    (hq : 0 < q) (room : 2*q+1 ≤ e) (hn : 0 < N) (hm : m ≤ N) (hw : n ≤ N) :
    (merge b m u n N cs).fee^q ≤ (coeffMerge b cs)^q*N^e := by
  induction cs with
  | nil => exact node_bound b hq room hn
  | cons c cs ih =>
    have big : 1 ≤ N^2 := Nat.pow_pos hn
    have lim : 2*c.char+3+1+(grid m n).length ≤ (2*c.char+5)*N^2 := by
      rw [grid_length]
      have two : m*n ≤ N^2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hm hw
      have first := Nat.le_mul_of_pos_right (2*c.char+4) big
      rw [show 2*c.char+5 = (2*c.char+4)+1 by omega,Nat.succ_mul (2*c.char+4) (N^2)]
      omega
    have add : (2*c.char+3+1+(grid m n).length)^q ≤ (2*c.char+5)^q*N^e := by
      apply Nat.le_trans (Nat.pow_le_pow_left lim _)
      rw [Nat.mul_pow,←Nat.pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by omega))
    rw [merge,choose_fee,coeffMerge,show ∀ x : Nat, x+(2*c.char+3)+1+(grid m n).length =
      x+(2*c.char+3+1+(grid m n).length) by intros; omega]
    exact sum_rate (sum_rate (node_bound c.branch hq room hn) ih) add

theorem rate (a : Family q e w) : ∀ n, 0 < n → fee a n ^ q ≤ (constant a) ^ q * n ^ e := by
  intro n hn
  rw [fee,constant,Nat.mul_pow,Nat.mul_pow 3, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _
    (merge_bound a.default a.other a.positive a.room hn (Nat.le_refl _) (Nat.le_refl _))

variable [DecidableEq F]

theorem node_ok (b : Branch q e w p) (valid : Valid b.tab F)
    (hn : 0 < N) (hm : m ≤ N) (hu : u ≤ w N) (hw : n ≤ N) :
    Works (node b m u n N) (domain m u n) (fun z => z ∈ grid m n) (product (F:=F) u) := by
  have pad := (padding b.tab.wide hn).1
  exact lifted (mult_ok b.tab valid (Nat.le_trans hm pad) (Nat.le_trans hu (b.fits N hn))
    (Nat.le_trans hw pad))

theorem merge_ok (b : Branch q e w 0) (cs : List (Alt q e w))
    (hn : 0 < N) (hm : m ≤ N) (hu : u ≤ w N) (hw : n ≤ N)
    (cover : (∀ c ∈ cs, (c.char:F) ≠ 0) → (b.tab.L:F) ≠ 0) :
    Works (merge b m u n N cs) (domain m u n) (fun z => z ∈ grid m n)
      (product (F:=F) u) := by
  induction cs with
  | nil =>
    exact node_ok b (valid b.cert Semiring.natCast_zero (cover (by simp))) hn hm hu hw
  | cons c cs ih =>
    rw [merge]
    apply choose_ok
    · intro z
      have nz : (c.branch.tab.L:F) ≠ 0 := by
        rw [c.branch.unit c.positive,Semiring.natCast_one]
        exact Ne.symm Field.zero_ne_one
      exact node_ok c.branch (valid c.branch.cert z nz) hn hm hu hw
    · intro nz
      apply ih
      intro tail
      apply cover
      intro d hd
      rcases List.mem_cons.mp hd with rfl|mem
      · exact nz
      exact tail d mem

theorem works (a : Family q e w) (hn : 0 < N) (hm : m ≤ N) (hu : u ≤ w N) (hw : n ≤ N) :
    Works (plan a m u n N) (domain m u n) (fun z => z ∈ grid m n) (product (F:=F) u) := by
  apply merge_ok a.default a.other hn hm hu hw
  intro none bad
  obtain ⟨p,pr,d,z⟩ := prime_factor a.default.denom bad
  obtain ⟨c,mem,eq⟩ := a.cover p pr d
  exact none c mem (by rw [eq,z])

#print axioms prime_factor
#print axioms sum_rate
#print axioms node_bound
#print axioms merge_bound
#print axioms rate
#print axioms node_ok
#print axioms merge_ok
#print axioms works
end TensorUniform
