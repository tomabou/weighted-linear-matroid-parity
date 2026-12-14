import ParityTwo
import ParityRectRun
import ParityPad

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
A time bound refers to one fixed finite instruction list. Fuel exhaustion,
abort and the correct return of an infeasibility answer are distinct.
-/
namespace FiveMachine
open Lean.Grind ParityCode ParityMachine ParitySquare

variable {σ F O P : Type}

inductive Status (O : Type) where
  | exhausted
  | failed
  | returned (answer : O) (elapsed : Nat)

def run (c : σ → Op σ F O) : Nat → σ → Status O
  | 0, _ => .exhausted
  | k+1, x => match c x with
    | .abort => .failed
    | .finish a => .returned a 1
    | .step y => match run c k y with
      | .returned a t => .returned a (t+1)
      | .exhausted => .exhausted
      | .failed => .failed

theorem run_iff {c : σ → Op σ F O} {k t : Nat} {a : O} {x : σ} :
    run c k x = .returned a t ↔ Walk c x t a ∧ t ≤ k := by
  constructor
  · induction k generalizing x t with
    | zero => simp [run]
    | succ k ih =>
      rw [run]
      cases e : c x with
      | abort => simp
      | finish o =>
        intro h
        cases h
        exact ⟨.finish e, by omega⟩
      | step y =>
        cases g : run c k y with
        | exhausted | failed => simp [g]
        | returned o j =>
          simp only [g]
          intro h
          cases h
          obtain ⟨w,l⟩ := ih g
          exact ⟨.step e w, by omega⟩
  · rintro ⟨w,l⟩
    induction w generalizing k with
    | finish e => cases k with
      | zero => omega
      | succ => simp [run,e]
    | step e _ ih => cases k with
      | zero => omega
      | succ k => simp [run,e,ih (k:=k) (by omega)]

theorem unique {c : σ → Op σ F O} {t r : Nat} {a b : O} {x : σ}
    (p : Walk c x t a) (q : Walk c x r b) : a = b ∧ t = r := by
  have e := (run_iff.mpr ⟨p,Nat.le_max_left t r⟩).symm.trans
    (run_iff.mpr ⟨q,Nat.le_max_right t r⟩)
  cases e
  exact ⟨rfl,rfl⟩

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

def Solved (p : Program) (k A : Nat) (sc : Scalars P) (u : Input F P) : Prop :=
  ∃ t a, run (code p sc u) t u.start = .returned a t ∧ u.right a ∧
    t^(2*k) ≤ (A*u.m)^(2*k)*u.n^(5*k+2)

/-- `On (fun _ _ => True)` is the uniform target. The predicate in the
other uses of `On` can only restrict the two dimensions. -/
def On (family : Nat → Nat → Prop) : Prop :=
  ∀ k : Nat, 0 < k → ∃ (p : Program) (A : Nat), 0 < A ∧
    ∀ (F P : Type) [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
      [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
      (sc : Scalars P) (u : Input F P), u.Legal → family u.m u.n → Solved p k A sc u

def Goal := On (fun _ _ => True)

theorem linear {p : Program} {sc : Scalars P} {u : Input F P} {t : Nat} {a : Answer}
    (k : Nat) (legal : u.Legal) (w : Walk (code p sc u) u.start t a)
    (correct : u.right a) (time : t ≤ 24*u.n) : Solved p k 24 sc u := by
  refine ⟨t,a,run_iff.mpr ⟨w,Nat.le_refl _⟩,correct,?_⟩
  have pos := legal.1
  have hn := Nat.lt_of_lt_of_le pos legal.2.1
  have lim : t ≤ (24*u.m)*u.n := Nat.le_trans time (Nat.mul_le_mul_right _ (by omega))
  calc
    _ ≤ ((24*u.m)*u.n)^(2*k) := Nat.pow_le_pow_left lim _
    _ = _ := Nat.mul_pow _ _ _
    _ ≤ (24*u.m)^(2*k)*u.n^(5*k+2) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by omega))

theorem odd : On (fun m _ => m % 2 = 1) := by
  intro k _
  refine ⟨[.no],24,by decide,?_⟩
  intro F P _ _ _ _ _ _ _ _ _ _ sc u h e
  exact linear k h (.finish (o:=none) rfl) (ParityPad.sound u (ParityPad.odd u e))
    (by have := h.1; have := h.2.1; omega)

theorem square : On (fun m n => m = n) := by
  intro k _
  refine ⟨ParitySquare.program,24,by decide,?_⟩
  intro F P _ _ _ _ _ _ _ _ _ _ sc u h e
  apply linear k h (ParitySquare.emits sc u) (ParitySquare.optimal h e)
  have := h.1
  unfold Input.n at *
  omega

theorem two : On (fun m _ => m = 2) := by
  intro k _
  refine ⟨ParityRectRun.prog,24,by decide,?_⟩
  intro F P _ _ _ _ _ _ _ _ _ _ sc u h e
  obtain ⟨t,time,w⟩ := ParityRectRun.executes sc e
  apply linear k h w (ParityTwo.optimal u e)
  have := h.2.1
  unfold Input.n at *
  omega

#print axioms run_iff
#print axioms unique
#print axioms linear
#print axioms odd
#print axioms square
#print axioms two
end FiveMachine
