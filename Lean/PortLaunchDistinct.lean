import PortLaunchTags

/-! The signed sum on any surviving launch pair differs from
the original launch tag. Even an exact primary-cost equality
cannot hide the surviving source. The test does not require the
winning-line registers to survive chart startup. -/
namespace PortLaunch
open Lean.Grind ParityCode ParityPrice ParityGrowth SinglePortStart
  PortController PortPivot PortEvent PortChart ForestDigits
open ParityPriceDigits (count)
variable {F P : Type} [Field F] [DecidableEq F]
  [IntModule P] [LE P] [DecidableLE P] (D : Job F P) {i j r : Nat}

def mark (j : Nat) (a : Int) (k : Nat) := if k=j then a else 0
theorem markSmall (j : Nat) {a : Int} (u : a=2 ∨ a=1) :
    ParityRoute.small (mark j a) := by
  intro k
  rw [mark]
  split <;> omega

theorem unitCode (m : j < grand D.u) (a : Int) :
    ParityRoute.code (mark j a) (List.range (grand D.u)) = a*32^j := by
  rw [List.range_eq_range']
  simpa only [Nat.zero_add,mark] using! ParityPriceDigits.digit _ _ 0 a m

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem singleMark (m : j < grand D.u) :
    aux D.sc 0 (List.range (grand D.u)) (mark j 1) = (pairPrice D.x j).aux := by
  rw [aux,unitCode D m,Int.one_mul,AddCommMonoid.zero_add]
  exact (D.stamped j m).2.symm

theorem doubleMark (m : j < grand D.u) :
    aux D.sc 0 (List.range (grand D.u)) (mark j 2) = tag D.sc j := by
  rw [aux,unitCode D m,AddCommMonoid.zero_add,IntModule.mul_zsmul]
  have p := D.sc.halves ((2:Int) • tag D.sc j)
  change D.sc.half ((2:Int) • tag D.sc j) = tag D.sc j
  grind

theorem distinct (m : j < grand D.u) (big : count D.u ≤ j) :
    -(stamp D).aux + -(stamp D).aux ≠ tag D.sc j := by
  intro eq
  have top : count D.u + D.d.top < grand D.u := Nat.add_lt_add_left D.offer.row _
  have mate : count D.u + D.d.mate < grand D.u := Nat.add_lt_add_left D.offer.col _
  have small := D.offer.line
  have line : D.d.line < grand D.u := Nat.lt_of_lt_of_le small (Nat.le_add_right ..)
  have equal :
      aux D.sc 0 (List.range (grand D.u)) (mark j 2) +
      aux D.sc 0 (List.range (grand D.u)) (mark D.d.line 2) =
      aux D.sc 0 (List.range (grand D.u)) (mark (count D.u+D.d.top) 1) +
      aux D.sc 0 (List.range (grand D.u)) (mark (count D.u+D.d.mate) 1) := by
    rw [doubleMark D m,doubleMark D line,singleMark D top,singleMark D mate]
    have a := congrArg Lex.aux (clock_eq D.sc D.u D.x D.d)
    change (stamp D).aux + (stamp D).aux =
      ((pairPrice D.x D.d.line).aux - (pairPrice D.x (count D.u+D.d.top)).aux) +
      ((pairPrice D.x D.d.line).aux - (pairPrice D.x (count D.u+D.d.mate)).aux) at a
    have b := taggedPair D line
    change (pairPrice D.x D.d.line).aux + (pairPrice D.x D.d.line).aux = _ at b
    grind
  have bad := sumAux D.sc (markSmall _ (.inl rfl)) (markSmall _ (.inl rfl))
    (markSmall _ (.inr rfl)) (markSmall _ (.inr rfl)) equal D.d.line (List.mem_range.mpr line)
  simp only [mark,ite_eq_right (show D.d.line ≠ j by omega),ite_true,
    ite_eq_right (show D.d.line ≠ count D.u + D.d.top by omega),
    ite_eq_right (show D.d.line ≠ count D.u + D.d.mate by omega)] at bad
  omega

#print axioms markSmall
#print axioms unitCode
#print axioms singleMark
#print axioms doubleMark
#print axioms distinct

end PortLaunch
