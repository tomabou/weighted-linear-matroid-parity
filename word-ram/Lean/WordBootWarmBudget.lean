import WordBootWarmCode

/-! Exact, logarithmic word-room witness for the seven-term source-price
startup. The room constant covers the combined Gram polynomial, not just
the individual coefficients. -/
namespace WordBootWarmBudget
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open WordRAM.FieldCPU.Gauss (Result)
open WordBootFullWarm (pc0 pc1)
open WordBootBasisBudget (baseCoeff oldBound)
open PortController (grand span)
open WordAudit (blockWidth)
open TensorBlocks (Table)

set_option maxRecDepth 7600

def K (g W : Nat) := 32*(2*(g*W)+2)
def tailBasis (T : Table) (tail : List Code) := Low32.Salary.Opening.warm (pc0 T)++tail
def coeff (T : Table) (tail : List Code) := baseCoeff T (pc0 T) (tailBasis T tail)+pc0 T+2000000
def bits (T : Table) (tail : List Code) (d n : Nat) :=
  logWords (coeff T tail) (max 3 (d+1)) n

theorem room {b B w : Nat} (s : Small b (28*B+200704*w+512)) :
    Linear.RoomFor b 7 4 B w 2 1 := by
  have a (j : Nat) (h : j≤66) : Small b j := s.down (by omega)
  refine ⟨a _ (by decide),a _ (by decide),nat_fits (a 2 (by decide)),
    nat_fits (a 1 (by decide)),nat_fits (a 1 (by decide)),
    s.down (by omega),s.down (by omega),a _ (by decide),s.down ?_,⟨s.down ?_,s.down ?_,s.down ?_⟩⟩
  all_goals try unfold gramMax
  all_goals omega

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P}

theorem all (T : Table) (tail : List Code) (legal : u.Legal) (even : u.m%2=0)
    {d W : Nat} (w : W≤(u.n+2)^d) :
    let b := bits T tail d u.n
    Small b (oldBound u) ∧ Small b (pc0 T+54) ∧ Small b ((u.m+1)*span u+2) ∧
    Small b (2*(2*(u.g*W)+W+1)) ∧ Small b (9*grand u) ∧
    Small b (K u.g W) ∧ 3*(2*(u.g*W)+2)≤K u.g W ∧
    Linear.RoomFor b 7 4 (K u.g W) (blockWidth (grand u)) 2 1 ∧
    Small b (WordBootBasisBudget.cap T (pc0 T) (tailBasis T tail) u) := by
  let A := coeff T tail
  let n := u.n+2
  let e := max 3 (d+1)
  let v := n^e
  let b := bits T tail d u.n
  have n1 : 1≤n := by unfold n; omega
  have nV : n≤v := by
    simpa only [v,Nat.pow_one] using Nat.pow_le_pow_right n1 (show 1≤e from by unfold e; omega)
  have v1 : 1≤v := Nat.le_trans n1 nV
  have a : 2000000≤A := by unfold A coeff; omega
  have capV {q : Nat} (x : q≤A*v) : Small b q := logWords_room _ _ _ _ x
  have grow {x : Nat} (hx : x≤A) : x≤A*v :=
    Nat.le_trans hx (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left A v1)
  have e3 : 3≤e := Nat.le_max_left _ _
  have ed : d+1≤e := Nat.le_max_right _ _
  have grow3 : n^3≤v := Nat.pow_le_pow_right n1 e3
  have growD : n^(d+1)≤v := Nat.pow_le_pow_right n1 ed
  have gn : u.g≤n := by unfold n Input.n; omega
  have gm : u.m≤n := Nat.le_trans legal.2.1 (Nat.le_add_right _ _)
  have G2 : grand u≤2*n := by
    unfold grand ParityPriceDigits.count
    unfold n Input.n at *
    omega
  have gpos : 1≤grand u := by unfold grand; have := legal.1;omega
  have wroom : blockWidth (grand u)≤8*v := by
    obtain ⟨pos,_,_,sq⟩ := WordAudit.blockDims gpos
    have a := Nat.le_mul_of_pos_right (blockWidth (grand u)) pos
    omega
  have dims : (u.m+1)*span u≤4*n^2 := by
    have a : u.m+1≤n := by unfold n; have := legal.2.1;omega
    have b : span u≤4*n := by unfold span n; omega
    have c := Nat.mul_le_mul a b
    rwa [show n*(4*n)=4*n^2 by ring] at c
  have dataRoom : (u.m+1)*span u+2≤6*v := by
    have z := Nat.pow_le_pow_right n1 (show 2≤e from by omega)
    omega
  have gcd : u.g*W≤v := by
    apply Nat.le_trans _ growD
    rw [Nat.pow_succ,Nat.mul_comm (n^d)]
    exact Nat.mul_le_mul gn w
  have pv : W≤v :=
    Nat.le_trans w (Nat.le_trans (Nat.pow_le_pow_right n1 (by omega : d≤d+1)) growD)
  have kroom : K u.g W≤128*v := by unfold K; omega
  have cr : 3*(2*(u.g*W)+2)≤K u.g W := by unfold K; omega
  have qprime : 28*K u.g W+200704*blockWidth (grand u)+512≤1610000*v := by omega
  have ceil := WordBootBasisBudget.capBound T (pc0 T) (tailBasis T tail) legal
  have bcap : WordBootBasisBudget.cap T (pc0 T) (tailBasis T tail) u≤A*v :=
    Nat.le_trans ceil (Nat.mul_le_mul (by unfold A coeff; omega) grow3)
  have prior : oldBound u≤WordBootBasisBudget.cap T (pc0 T) (tailBasis T tail) u := by
    unfold WordBootBasisBudget.cap WordRAM.FieldCPU.Gauss.ceiling
    omega
  exact ⟨capV (Nat.le_trans prior bcap),
    capV (grow (by unfold A coeff; omega)),
    capV (Nat.le_trans dataRoom (Nat.mul_le_mul_right v (show 6≤A by omega))),
    capV (Nat.le_trans (by omega : 2*(2*(u.g*W)+W+1)≤8*v) (Nat.mul_le_mul_right v (show 8≤A by omega))),
    capV (Nat.le_trans (by omega : 9*grand u≤18*v) (Nat.mul_le_mul_right v (show 18≤A by omega))),
    capV (Nat.le_trans kroom (Nat.mul_le_mul_right v (show 128≤A by omega))),cr,
    room (capV (Nat.le_trans qprime (Nat.mul_le_mul_right v (show 1610000≤A by omega)))),capV bcap⟩

#print axioms all
end WordBootWarmBudget
