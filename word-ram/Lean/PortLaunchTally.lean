import PortLaunchZero

/-! Single forward pass over the signed archive.
Every selected ordinary pair and every residual launch pair contributes
one mark. The first mark is the old winner, the last mark fixes the
clock, and the final two holes are exactly the two consumed launches. -/
namespace PortLaunch
open Lean.Grind ParityCode ParityPrice ParityGrowth SinglePortStart
  PortController PortPivot PortEvent PortChart
open ParityPriceDigits (count)
variable {F P : Type} [Field F] [DecidableEq F]
  [IntModule P] [LE P] [DecidableLE P] {D : Job F P} {j : Nat} {x : Ctrl F P}

structure Counters (P : Type) where
  rows : Nat
  holes : Nat
  line : Nat
  top : Nat
  mate : Nat
  time : Lex P

def below (k i : Nat) := if k < i then 1 else 0
def tLine (D : Job F P) := count D.u + D.d.top
def mLine (D : Job F P) := count D.u + D.d.mate

structure Counts (D : Job F P) (j : Nat) (w : Counters P) : Prop where
  mark : w.rows + below (tLine D) j + below (mLine D) j =
    1 + below D.d.line j + (j-count D.u)
  total : w.rows + w.holes = j+1
  early : D.d.line < j → w.line = D.d.line
  high : tLine D < j → w.top = tLine D ∧ w.mate = mLine D
  mid : mLine D < j → j ≤ tLine D → w.top = mLine D
  extra : 3 ≤ w.rows → w.time = -stamp D

def initial (time : Lex P) : Counters P := ⟨1,0,0,0,0,time⟩
def Counters.hit (w : Counters P) (j : Nat) (p : Lex P) : Counters P :=
  ⟨w.rows+1,w.holes,if w.rows≤1 then j else w.line,w.top,w.mate,p⟩
def Counters.hole (w : Counters P) (j : Nat) : Counters P :=
  ⟨w.rows,w.holes+1,w.line,j,w.top,w.time⟩

theorem beginCount (D : Job F P) (p : Lex P) : Counts D 0 (initial p) := by
  exact ⟨by simp [initial,below],rfl,by omega,by omega,by omega,fun h => False.elim (by
    simp only [initial] at h;omega)⟩

theorem which (D : Job F P) (h : j < grand D.u) :
    2*j ∈ B D ↔ j = D.d.line ∨
      (count D.u ≤ j ∧ j ≠ tLine D ∧ j ≠ mLine D) := by
  have := D.offer.line
  by_cases m : j < count D.u
  · rw [B,(ordinary_member D.even D.offer m).1]
    omega
  rw [(high D h (Nat.le_of_not_gt m)).2,tLine,mLine]
  omega

variable {w : Counters P}
theorem Counts.hole (a : Counts D j w) (h : j < grand D.u) (miss : 2*j ∉ B D) :
    Counts D (j+1) (w.hole j) := by
  rw [which D h] at miss
  have line := D.offer.line
  have down : mLine D < tLine D := Nat.add_lt_add_left D.offer.down _
  have start : count D.u ≤ mLine D := Nat.le_add_right ..
  obtain ⟨mark,total,early,high,mid,extra⟩ := a
  refine ⟨?_,?_,?_,?_,?_,extra⟩ <;> simp only [Counters.hole]
  · unfold below at mark ⊢
    split <;> grind
  · omega
  · intro e;exact early (by omega)
  · intro e
    have t : j = tLine D := by omega
    exact ⟨t,mid (by omega) (by omega)⟩
  intro e b;omega

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

omit [LT P] [Std.LawfulOrderLT P] in
theorem Counts.hit (a : Counts D j w) (s : Signed D x) (h : j < grand D.u)
    (mem : 2*j ∈ B D) :
    Counts D (j+1) (w.hit j (ParityPrice.half D.sc
      (read D.u x (2*j) + read D.u x (2*j+1)))) := by
  have m := (which D h).mp mem
  have line := D.offer.line
  have down : mLine D < tLine D := Nat.add_lt_add_left D.offer.down _
  have start : count D.u ≤ mLine D := Nat.le_add_right ..
  obtain ⟨mark,total,early,high,mid,_⟩ := a
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> simp only [Counters.hit]
  · unfold below at mark ⊢
    split <;> grind
  · omega
  · intro e
    unfold below at mark
    split
    · grind
    · apply early
      grind
  · intro e
    exact high (by omega)
  · intro e b
    exact mid (by omega) (by omega)
  intro many
  have late : count D.u ≤ j := by
    unfold below at mark
    grind
  rw [launchMass s h late mem]
  have a := halves D.sc (-stamp D + -stamp D)
  grind

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem Counts.finish (a : Counts D (grand D.u) w) :
    w.rows = D.u.m ∧ w.holes = count D.u + 1 ∧ w.line = D.d.line ∧
    w.top = tLine D ∧ w.mate = mLine D ∧ w.time = -stamp D := by
  have line := D.offer.line
  have large := D.start.large
  have top : tLine D < grand D.u := Nat.add_lt_add_left D.offer.row _
  have mate : mLine D < grand D.u := Nat.add_lt_add_left D.offer.col _
  have l : D.d.line < grand D.u := Nat.lt_of_lt_of_le line (Nat.le_add_right ..)
  have e := a.mark
  rw [below,ite_eq_left top,below,ite_eq_left mate,below,ite_eq_left l,grand] at e
  have k := a.total
  rw [grand] at k
  exact ⟨by omega,by omega,a.early l,(a.high top).1,(a.high top).2,a.extra (by omega)⟩

#print axioms beginCount
#print axioms which
#print axioms Counts.hole
#print axioms Counts.hit
#print axioms Counts.finish

end PortLaunch
