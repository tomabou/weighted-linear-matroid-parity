import WordBootExtendedBudget
import WordPriceWidth

/-! One logarithmic word size can accommodate both the cold prefix and
all bounded primary-coordinate arithmetic of the reachable source,
including polynomial-size subtotals and small fixed-coefficient
expressions. Auxiliary digits are treated separately. -/
namespace WordGlobalWidth
set_option linter.unusedSectionVars false
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open WordSize (maxPrice)
open WordAudit (blockWidth)

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P] {u : Input F P}

def reserve (d n : Nat) := 32*logWords 64 (d+1) n
def bits (cold d n : Nat) := cold+reserve d n+12*logUnit n

theorem supply {d W : Nat} (h : W≤(u.n+2)^d) : WordSize.width u W≤reserve d u.n := by
  let n := u.n+2
  let v := n^(d+1)
  have p : 1≤n := by unfold n;omega
  have S : n≤v := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right p (show 1≤d+1 from by omega)
  have Z : W≤v := Nat.le_trans h (Nat.pow_le_pow_right p (Nat.le_succ _))
  have hs : 2*u.n+W+32≤64*v := by unfold n at S;omega
  have pos : 2*u.n+W+32>0 := by omega
  have cap : 2*u.n+W+32<2^logWords 64 (d+1) u.n := logWords_room _ _ _ _ hs
  have small := (Nat.log2_lt (Nat.ne_of_gt pos)).mpr cap
  unfold WordSize.width WordSize.bits reserve
  exact Nat.mul_le_mul_left _ (by omega)

theorem growth (n : Nat) (j : Nat) (le : j≤12) :
    (n+2)^j≤2^(12*logUnit n) := by
  have top : n+2<2^logUnit n :=
    (Nat.log2_lt (by omega)).mp (by unfold logUnit;omega)
  have pad : (n+2)^j≤(2^logUnit n)^12 :=
    Nat.le_trans (Nat.pow_le_pow_left (Nat.le_of_lt top) _)
      (Nat.pow_le_pow_right (Nat.two_pow_pos _) le)
  simpa only [Nat.pow_mul,Nat.mul_comm 12 (logUnit n)] using pad

theorem cut {cold d W : Nat} (legal : u.Legal) (h : W≤(u.n+2)^d) (j : Nat) (hj : j≤12) :
    Small (bits cold d u.n) ((32*maxPrice u W)*(u.n+2)^j) := by
  have price := WordSize.room u W legal
  have inWord : 32*maxPrice u W<2^reserve d u.n :=
    Nat.lt_of_lt_of_le price (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (supply h))
  have rest := growth u.n j hj
  have q : (32*maxPrice u W)*(u.n+2)^j<2^reserve d u.n*2^(12*logUnit u.n) := by
    have p : 0<(u.n+2)^j := Nat.pow_pos (by omega)
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right inWord p) (Nat.mul_le_mul_left _ rest)
  unfold Small bits
  rw [Nat.pow_add,Nat.pow_add]
  have mul : 2^reserve d u.n≤2^cold*2^reserve d u.n := by
    simpa only [Nat.mul_comm] using Nat.le_mul_of_pos_right (2^reserve d u.n) (Nat.two_pow_pos cold)
  exact Nat.lt_of_lt_of_le q (Nat.mul_le_mul_right _ mul)


theorem small_up {b a z : Nat} (h : Small a z) (j : a≤b) : Small b z :=
  Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) j)

theorem room_up {a b n m K w : Nat} {p q : Int} (h : Linear.RoomFor a n m K w p q) (j : a≤b) :
    Linear.RoomFor b n m K w p q :=
  ⟨small_up h.terms j,small_up h.coef j,small_up h.scalar j,small_up h.divisor j,small_up h.square j,
    small_up h.primary j,small_up h.slot j,small_up h.digit j,small_up h.bulk j,
    ⟨small_up h.sums.digitSum j,small_up h.sums.gramSum j,small_up h.sums.quadSum j⟩⟩

theorem words (cold c d n : Nat) (h : cold≤c*logUnit n) :
    logUnit n≤bits cold d n ∧
    bits cold d n≤(c+32*((64+1).log2+(d+1)+2)+12)*logUnit n := by
  have lower : logUnit n≤12*logUnit n := by omega
  have upper := Nat.mul_le_mul_left 32 (logWords_width 64 (d+1) n).2
  have upper' : reserve d n≤(32*((64+1).log2+(d+1)+2))*logUnit n := by
    unfold reserve
    rw [Nat.mul_assoc]
    exact upper
  unfold bits
  refine ⟨by omega,?_⟩
  rw [Nat.add_mul,Nat.add_mul]
  omega

theorem mainFit {T : TensorBlocks.Table} {sc : Scalars P} {x : PortChart.Exit.RoundState.Rotor.Sheet F P}
    {w : Nat→Int} {W cold d : Nat} (big : 4≤u.m) (even : u.m%2=0) (legal : u.Legal)
    (input : WordBootWeightSpec.weightsOK u sc w) (lim : ∀i<u.g,(w i).natAbs≤W)
    (grow : W≤(u.n+2)^d) (re : WordRelative.Source.Reach T sc u x) :
    WordSize.touches sc u x (maxPrice u W) ∧ Small (bits cold d u.n) (32*maxPrice u W) := by
  have ints : WordSize.Axis.Integers sc u W := fun i m=>⟨w i,input i m,lim i m⟩
  have b := cut (cold:=cold) legal grow 0 (by decide)
  rw [Nat.pow_zero,Nat.mul_one] at b
  exact ⟨WordSize.localBound big even legal ints re,b⟩

theorem address {cold A d n j : Nat} (h : Small cold A) (j12 : j≤12) :
    Small (bits cold d n) (A*(n+2)^j) := by
  have hn : 0<(n+2)^j := Nat.pow_pos (by omega)
  have p : A*(n+2)^j<2^cold*(n+2)^j := Nat.mul_lt_mul_of_pos_right h hn
  have q : 2^cold*(n+2)^j≤2^cold*2^(12*logUnit n) :=
    Nat.mul_le_mul_left _ (growth n j j12)
  have add : 2^cold≤2^cold*2^reserve d n :=
    Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  unfold Small bits
  rw [Nat.pow_add,Nat.pow_add]
  exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le p q) (Nat.mul_le_mul_right _ add)

#print axioms address
#print axioms words
#print axioms mainFit
#print axioms cut
#print axioms room_up
end WordGlobalWidth
