import WordPriceWindow
namespace WordSize
open Lean.Grind ParityCode ParityPrice ParityGuard ParityProgressWitness ParityShieldPort
  PortChart.Exit ForestLine.Executable
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
set_option linter.unusedSectionVars false
variable {F P : Type} [IntModule P] [LE P] [DecidableLE P] [DecidableEq F] [Field F]
  {sc : Scalars P} {u : Input F P} {a : Desk F P} {s : Frontline F P}
  {w : Books P} {mark : Nat → Option Nat}
  {i j k d t B S M A H n : Nat} {δ : Lex P} {π : Axis (Lex P)}

variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {z : Frontline F P} {v : Books P} {c : Cutout}

open ParityBud BoardWalk RoundState RoundState.Rotor Reopen
open PortController (span grand)
variable {x y e : Sheet F P} {D E : PortLedger.Record} {bill : Bill}
  {go : Rotor.Ready sc u x} {bs : List Bill} {T : Nat}

open ParityDefect (single)
variable {L : List Nat} {h : Harvest F P} {g : Nat × Nat}
open ParityPriceDigits (count)


inductive Run (sc : Scalars P) (u : Input F P) :
    Sheet F P → Sheet F P → Nat → Prop where
  | base {x : Sheet F P} : Run sc u x x 0
  | debit {x y z : Sheet F P} {go : Rotor.Ready sc u y} {D E : PortLedger.Record} {bill : Bill} {T : Nat}
      (prev : Run sc u x y T) (track : Tracked u y D) (busy : 0<y.debt u)
      (paid : Rotor.Debit go D z E bill) : Run sc u x z (T+1)
  | renew {x y : Sheet F P} {T : Nat} (prev : Run sc u x y T)
      (r : y.harvest.Restart sc u y.routes) (count : y.book.cs.length ≤ 2*grand u) :
      Run sc u x (y.reenter sc u) (T+1)

theorem Run.extend (prev : Run sc u e x T) (track : Tracked u x D)
    (busy : 0<x.debt u) (step : WordOrbit.Path go D y E bs) : Run sc u e y (T+bs.length) := by
  induction step generalizing T with
  | nil => exact prev
  | @cons a b c d e f g h bs paid rest ih =>
    have v := prev.debit track busy paid
    rw [List.length_cons,show T+(bs.length+1)=T+1+bs.length by omega]
    exact ih v paid.next (by unfold Sheet.debt;rw [paid.basis];exact busy)

theorem Run.tether (run : Run sc u x y T) (p : Tether π S u x.line) : Tether π S u y.line := by
  induction run with
  | base => exact p
  | debit _ _ _ paid ih => exact ih.debit paid
  | renew _ r _ ih => exact ih.reenter r

theorem Run.decreases (p : Run sc u x y T) : now y ≤ now x := by
  induction p with
  | base => exact Std.le_refl _
  | debit _ _ _ paid ih => exact Std.le_trans (monotone paid) ih
  | renew _ _ _ ih => exact ih

#print axioms Run.extend
end WordSize
