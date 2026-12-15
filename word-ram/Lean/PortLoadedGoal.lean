import PortBoot

/-!
Only the actual segment from PC 63 to PC 22 remains. The integer and
price startup, dense field loader, odd case, test for a selected penalty
and emission all run on the original, unextended interpreter.
-/
namespace PortController
open Lean.Grind ParityCode ParityMachine ParityRectRun ParitySquare FiveMachine

theorem chargeMN {C d m n k t T : Nat} (hn : 0 < n)
    (ht : t^(2*k) ≤ (C*m)^(2*k)*n^(5*k+2)) (extra : T ≤ t + d*m*n) :
    T^(2*k) ≤ ((2*(C+d))*m)^(2*k)*n^(5*k+2) := by
  have cheap : (d*m*n)^(2*k) ≤ (d*m)^(2*k)*n^(5*k+2) := by
    rw [Nat.mul_pow (d*m) n]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by omega))
  have mx : (max t (d*m*n))^(2*k) ≤ ((C+d)*m)^(2*k)*n^(5*k+2) := by
    rcases Nat.le_total t (d*m*n) with l | r
    · rw [Nat.max_eq_right l]
      exact scale (by omega) cheap
    · rw [Nat.max_eq_left r]
      exact scale (by omega) ht
  have ma := Nat.le_max_left t (d*m*n)
  have mb := Nat.le_max_right t (d*m*n)
  calc
    _ ≤ (2 * max t (d*m*n))^(2*k) := Nat.pow_le_pow_left (by omega) _
    _ = 2^(2*k) * (max t (d*m*n))^(2*k) := Nat.mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ mx
    _ = _ := by rw [Nat.mul_assoc 2 (C+d) m,Nat.mul_pow 2,Nat.mul_assoc]

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable (tail : Program) (sc : Scalars P) (u : Input F P)

def LoadedSpec (k C : Nat) : Prop :=
  ∀ x : Ctrl F P, Loaded sc u x →
    ∃ t y, Segment (runL tail sc u) x y t ∧ Exit sc u y ∧
      t^(2*k) ≤ (C*u.m)^(2*k)*u.n^(5*k+2)

theorem bodyOfLoaded {k C : Nat} (legal : u.Legal) (even : u.m % 2 = 0)
    (h : LoadedSpec tail sc u k C) : BodySpec (loader tail) sc u k (2*(C+32)) := by
  intro x hx
  obtain ⟨a,p,v,hp,ha⟩ := load tail sc legal even hx
  obtain ⟨t,y,w,hy,ht⟩ := h a ha
  exact ⟨_,_,join v w,hy,chargeMN (Nat.lt_of_lt_of_le legal.1 legal.2.1) ht (by omega)⟩

def LoadedCore : Prop :=
  ∀ k : Nat, 0 < k → ∃ (tail : Program) (C : Nat),
    ∀ (F P : Type) [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
       [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
       (sc : Scalars P) (u : Input F P), u.Legal → u.m % 2 = 0 → LoadedSpec tail sc u k C

theorem coreOfLoaded (engine : LoadedCore) : Core := by
  intro k hk
  obtain ⟨b,C,run⟩ := engine k hk
  refine ⟨loader b,2*(C+32),?_⟩
  intro F P _ _ _ _ _ _ _ _ _ _ sc u h e
  exact bodyOfLoaded b sc u h e (run F P sc u h e)

theorem loadedGoal (engine : LoadedCore) : FiveMachine.Goal :=
  goal (coreOfLoaded engine)

#print axioms bodyOfLoaded
#print axioms loadedGoal
end PortController

