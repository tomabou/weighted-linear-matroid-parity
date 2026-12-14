import PortLaunchRead
/-! A true zero sentinel is strictly outside the live signed panel.
The primary component can be tied and is never inspected here. -/
namespace PortLaunch
open Lean.Grind ParityCode ParityPrice ParityGrowth SinglePortStart
  PortController PortPivot PortEvent PortChart ForestDigits
open ParityPriceDigits (count)
variable {F P : Type} [Field F] [DecidableEq F]
  [IntModule P] [LE P] [DecidableLE P] {D : Job F P} {j : Nat} {x : Ctrl F P}

theorem launchMass (s : Signed D x) (h : j < grand D.u) (m : count D.u ≤ j)
    (inB : 2*j ∈ B D) :
    read D.u x (2*j) + read D.u x (2*j+1) = -stamp D + -stamp D := by
  have no := (high D h m).1
  have e := totalColumns D.u D.even
  rw [readExact s (by omega),readExact s (by omega)]
  change resumeH D.u D.sc D.x D.d _ + resumeH D.u D.sc D.x D.d _ = _
  unfold B at inB no
  rw [resumeH,ite_eq_left inB,resumeH,ite_eq_right no]
  change -atPrice D.u D.x (stamp D) (2*j) + atPrice D.u D.x (stamp D) (2*j+1) = _
  rw [atPrice,atPrice]
  simp only [show 2*j/2=j by omega,show (2*j+1)/2=j by omega,
    ite_eq_right (Nat.not_lt.mpr m),ite_eq_left (show 2*j%2=0 by omega),
    ite_eq_right (show ¬(2*j+1)%2=0 by omega)]
  grind

theorem sentinel (s : Signed D x) :
    mass D.u x (grand D.u) = 0 := by
  have e := totalColumns D.u D.even
  have str : span D.u + 2 ≤ D.N := by
    have := D.positive
    have := D.m
    unfold Job.N span
    omega
  have zero (i : Nat) (h : span D.u ≤ i) (k : i < D.N) : read D.u x i = 0 :=
    (s i k).trans (ite_eq_right (Nat.not_lt.mpr h))
  rw [mass,zero _ (by omega) (by omega),zero _ (by omega) (by omega)]
  exact AddCommMonoid.zero_add _

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem timeDigit (D : Job F P) : -(stamp D).aux + -(stamp D).aux ≠ 0 := by
  intro eq
  have top : count D.u + D.d.top < grand D.u := Nat.add_lt_add_left D.offer.row _
  have mate : count D.u + D.d.mate < grand D.u := Nat.add_lt_add_left D.offer.col _
  have small := D.offer.line
  have line : D.d.line < grand D.u := Nat.lt_of_lt_of_le small (Nat.le_add_right ..)
  have equal :
      aux D.sc 0 (List.range (grand D.u)) (mark D.d.line 1) +
      aux D.sc 0 (List.range (grand D.u)) (mark D.d.line 1) =
      aux D.sc 0 (List.range (grand D.u)) (mark (count D.u+D.d.top) 1) +
      aux D.sc 0 (List.range (grand D.u)) (mark (count D.u+D.d.mate) 1) := by
    rw [singleMark D line,singleMark D top,singleMark D mate]
    have a := congrArg Lex.aux (clock_eq D.sc D.u D.x D.d)
    change (stamp D).aux + (stamp D).aux =
      ((pairPrice D.x D.d.line).aux - (pairPrice D.x (count D.u+D.d.top)).aux) +
      ((pairPrice D.x D.d.line).aux - (pairPrice D.x (count D.u+D.d.mate)).aux) at a
    grind
  have bad := sumAux D.sc (markSmall _ (.inr rfl)) (markSmall _ (.inr rfl))
    (markSmall _ (.inr rfl)) (markSmall _ (.inr rfl)) equal D.d.line (List.mem_range.mpr line)
  simp only [mark,ite_true,ite_eq_right (show D.d.line ≠ count D.u + D.d.top by omega),
    ite_eq_right (show D.d.line ≠ count D.u + D.d.mate by omega)] at bad
  omega

theorem nonzero (s : Signed D x) (h : j < grand D.u) :
    mass D.u x j ≠ 0 := by
  have pos := ParityPriceDigits.monotone D.sc 0 (32^j) (by exact Int.pow_pos (by decide))
  rw [IntModule.zero_zsmul] at pos
  change 0 < tag D.sc j at pos
  by_cases mem : 2*j ∈ B D
  · by_cases m : j < count D.u
    · rw [ordinarySum s m mem]
      grind
    rw [launchSum s h (Nat.le_of_not_gt m) mem]
    exact timeDigit D
  rw [absent s h mem]
  grind

#print axioms launchMass
#print axioms sentinel
#print axioms timeDigit
#print axioms nonzero

end PortLaunch
