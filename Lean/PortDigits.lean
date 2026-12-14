import PortFirstGoal

/-! At the first positive event the ordered tag difference determines the sending row and the receiving line without scanning the field support twice. -/
namespace PortEvent
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} {u : Input F P} {x : Ctrl F P} {i j a b : Nat}

/-- A geometric digit dominates two earlier digits, even when the
    smaller two coincide. -/
theorem magnitude (a b c : Nat) (ha : a < c) (hb : b < c) :
    (32 : Int)^a + 32^b < 32^c := by
  have dom (d : Nat) (hd : d < c) : (32 : Int)^d ≤ 32^(c-1) := by
    by_cases e : d=c-1
    · exact e ▸ Int.le_refl _
    · exact Int.le_of_lt (Int.pow_lt_pow_of_lt (a:=32) (by decide) (by omega))
  have step := Int.pow_succ (32:Int) (c-1)
  rw [show (c-1).succ=c by omega] at step
  have pa : 0 < (32:Int)^a := Int.pow_pos (by decide)
  have da := dom a ha
  have db := dom b hb
  omega

variable [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}
  [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

def digit (x : Ctrl F P) (j : Nat) : P := x.value (slot j+1)

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem twiceDigit (p : Written sc u x (grand u)) (l : j < grand u) :
    digit x j + digit x j = ParityPrice.tag sc j := by
  rw [digit,(p _ l).2]
  exact sc.halves _

theorem posDigit (p : Written sc u x (grand u)) (l : j < grand u) : 0 < digit x j := by
  have h := ParityPriceDigits.monotone sc 0 ((32:Int)^j) (Int.pow_pos (by decide))
  rw [IntModule.zero_zsmul] at h
  have eq := twiceDigit p l
  unfold ParityPrice.tag at eq
  grind

theorem lessDigit (p : Written sc u x (grand u)) (l : j < grand u) (lt : i < j) :
    digit x i < digit x j := by
  have h := ParityPriceDigits.monotone sc ((32:Int)^i) ((32:Int)^j)
    (Int.pow_lt_pow_of_lt (a:=32) (by decide) lt)
  have l₁ := twiceDigit p (Nat.lt_trans lt l)
  have l₂ := twiceDigit p l
  unfold ParityPrice.tag at l₁ l₂
  grind

theorem dominate (p : Written sc u x (grand u)) (l : j < grand u)
    (ha : a < j) (hb : b < j) : digit x a + digit x b < digit x j := by
  have h := ParityPriceDigits.monotone sc _ _ (magnitude a b j ha hb)
  rw [IntModule.add_zsmul] at h
  have l₁ := twiceDigit p (Nat.lt_trans ha l)
  have l₂ := twiceDigit p (Nat.lt_trans hb l)
  have l₃ := twiceDigit p l
  unfold ParityPrice.tag at l₁ l₂ l₃
  grind

def AtBest (u : Input F P) (x : Ctrl F P) (i j : Nat) :=
  i < u.m ∧ j < count u ∧ best x = gap u x i j

theorem negative (p : Written sc u x (grand u)) (h : AtBest u x i j) (lt : a < count u+i) :
    digit x a + x.value 10 ≤ 0 := by
  have da := dominate p (show count u + i < grand u by have := h.1; unfold grand;omega)
    lt (show j < count u+i by have := h.2.1;omega)
  have e : x.value 10 = digit x j - digit x (count u+i) := congrArg Lex.aux h.2.2
  grind

theorem present (p : Written sc u x (grand u)) (h : AtBest u x i j) :
    digit x (count u+i) + x.value 10 = digit x j ∧ 0 < digit x j := by
  have e : x.value 10 = digit x j - digit x (count u+i) := congrArg Lex.aux h.2.2
  exact ⟨by grind,posDigit p (by have := h.2.1;unfold grand;omega)⟩

theorem locateUnique (p : Written sc u x (grand u)) (h : AtBest u x i j) (k : AtBest u x a b) :
    i = a ∧ j = b := by
  have m := present p h
  have n := present p k
  have ia : i=a := by
    by_cases l : i < a
    · have := negative p k (a:=count u+i) (by omega)
      grind
    by_cases r : a < i
    · have := negative p h (a:=count u+a) (by omega)
      grind
    omega
  subst a
  refine ⟨rfl,?_⟩
  by_cases l : j < b
  · have := lessDigit p (show b < grand u by have := k.2.1;unfold grand;omega) l
    grind
  by_cases r : b < j
  · have := lessDigit p (show j < grand u by have := h.2.1;unfold grand;omega) r
    grind
  omega

#print axioms locateUnique
end PortEvent
