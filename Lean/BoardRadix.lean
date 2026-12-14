import BoardVolumeCode
/-! Top-down signed radix reader. One table lookup, at most two
comparisons and two additions per digit. No integer division of price
coordinates, invocations of an inverse of the ordered group, or
noncomputable choices. -/
namespace PortChart.Exit.Slice
open Lean.Grind ParityCode ParityPrice ParityBud
open ForestLine (coeff)
open ParityGrowth (sign)
variable {P : Type} [IntModule P] [LE P] [DecidableLE P] [Std.IsLinearOrder P]
  [LT P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P}
set_option maxHeartbeats 2300000
set_option linter.unusedSectionVars false

def reader (sc : Scalars P) : Nat→P→List Nat
  | 0,_ => []
  | n+1,x =>
    let p := tag sc n
    if p≤x then n::reader sc n (x-(p+p))
    else if x≤ -p then n::reader sc n (x+(p+p))
    else reader sc n x

theorem splitLast (f : Nat→Int) (L : List Nat) (n : Nat) :
    ParityRoute.code f (L++[n]) =
      ParityRoute.code f L + (32:Int)^L.length*f n := by
  induction L with
  | nil => simp [ParityRoute.code]
  | cons i L ih =>
    rw [List.cons_append,ParityRoute.code,ih,ParityRoute.code,List.length_cons,
      Int.pow_succ,Int.mul_add,←Int.mul_assoc,Int.mul_comm 32 ((32:Int)^L.length)]
    omega

theorem openLast (f : Nat→Int) (n : Nat) :
    ParityRoute.code f (List.range (n+1)) =
      ParityRoute.code f (List.range n) + (32:Int)^n*f n := by
  rw [List.range_succ,splitLast,List.length_range]

theorem trit (B L : List Nat) (n : Nat) :
    digits B L n=0 ∨ digits B L n=2 ∨ digits B L n= -2 := by
  unfold digits coeff sign
  split <;> (try split) <;> decide

theorem residual (B L : List Nat) (n : Nat) :
    let r := ParityRoute.code (digits B L) (List.range n);
    -((32:Int)^n) < r ∧ r < (32:Int)^n := by
  induction n with
  | zero => simp [ParityRoute.code]
  | succ n ih =>
    dsimp only
    rw [openLast,Int.pow_succ]
    rcases trit B L n with e|e|e <;> rw [e] <;> omega

theorem peel (sc : Scalars P) (r : Int) (n : Nat)
    (lo : -((32:Int)^n)<r) (hi : r<(32:Int)^n) :
    -tag sc n < r • sc.unitW ∧ r • sc.unitW < tag sc n := by
  have l := ParityPriceDigits.monotone sc _ _ lo
  rw [IntModule.neg_zsmul] at l
  exact ⟨l,ParityPriceDigits.monotone sc _ _ hi⟩

theorem parsed (sc : Scalars P) (B L : List Nat) (n : Nat) :
    reader sc n (ParityRoute.code (digits B L) (List.range n) • sc.unitW)=
      ((List.range n).filter (fun k=>decide (2*k∈L))).reverse := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have lo := peel sc (ParityRoute.code (digits B L) (List.range n)) n (residual B L n).1 (residual B L n).2
    have pos : 0<tag sc n := by grind
    rw [openLast,IntModule.add_zsmul,reader,List.range_succ,List.filter_append,List.reverse_append]
    by_cases yes : 2*n∈L
    · have z : digits B L n=2 ∨ digits B L n= -2 := by
        simp only [digits,ite_eq_left yes,coeff,sign]
        split <;> decide
      simp only [List.filter_cons,decide_eq_true yes,↓reduceIte,List.filter_nil,
        List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append]
      rcases z with z|z
      · rw [z,show ((32:Int)^n*2)=(32:Int)^n+32^n by omega,IntModule.add_zsmul]
        rw [ite_eq_left (by unfold tag at *;grind)]
        rw [show (ParityRoute.code (digits B L) (List.range n) • sc.unitW +
               ((32:Int)^n • sc.unitW+(32:Int)^n • sc.unitW)) -
               (tag sc n + tag sc n) =
               ParityRoute.code (digits B L) (List.range n) • sc.unitW by unfold tag;grind,ih]
      · rw [z,show ((32:Int)^n* -2) = -((32:Int)^n+32^n) by omega,
          IntModule.neg_zsmul,IntModule.add_zsmul]
        rw [ite_eq_right (by unfold tag at *;grind),ite_eq_left (by unfold tag at *;grind)]
        rw [show (ParityRoute.code (digits B L) (List.range n) • sc.unitW +
               -((32:Int)^n • sc.unitW+(32:Int)^n • sc.unitW)) +
               (tag sc n + tag sc n) =
               ParityRoute.code (digits B L) (List.range n) • sc.unitW by unfold tag;grind,ih]
    · have z : digits B L n=0 := by simp [digits,yes]
      rw [z,Int.mul_zero,IntModule.zero_zsmul,AddCommMonoid.add_zero,ite_eq_right (by grind),
        ite_eq_right (by grind),ih]
      simp [yes]

#print axioms parsed
end PortChart.Exit.Slice
