import WordPriceDynamic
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


def changeBound (u : Input F P) (S : Nat) := limit u S + limit u S
def faces (u : Input F P) (S t : Nat) := t*(2*changeBound u S)
def charge (u : Input F P) (S cap : Nat) :=
  changeBound u S + (2*grand u)*faces u S cap + (2*grand u)*faces u S cap + 2*(grand u*S)
def highest (u : Input F P) (S cap t : Nat) := 6*S+t*charge u S cap

theorem Run.sized {cap : Nat} (run : Run sc u x y T) (len : T≤cap)
    (start : Window (mainAxis sc) (6*S) 0 x.line x.book)
    (root : Tether (mainAxis sc) S u x.line)
    (wt : Weight (mainAxis sc) S sc u) (hi : (mainAxis sc).Small (3*S) (now x)) :
    Window (mainAxis sc) (highest u S cap T) (faces u S T) y.line y.book ∧
    (mainAxis sc).Small (limit u S) (now y) := by
  induction run with
  | base =>
    exact ⟨by simpa only [highest,faces,Nat.zero_mul,Nat.add_zero] using start,hi.mono (by unfold limit;omega)⟩
  | @debit y z go D E bill t prev track busy tr ih =>
    obtain ⟨p,o⟩ := ih (by omega)
    have src := prev.tether root
    obtain ⟨_,lat⟩ := p.integral tr o wt src
    have yes : 0<z.debt u := by unfold Sheet.debt;rw [tr.basis];exact busy
    have f := budget tr.after tr.next yes (src.debit tr) wt (prev.debit track busy tr).decreases hi lat
    have a := p.debit tr (tickets go track) (o.sub f)
    refine ⟨a.mono ?_ ?_, f⟩
    · have le : faces u S t+2*(limit u S+limit u S) ≤ faces u S cap := by
        simpa only [faces,changeBound,Nat.succ_mul t] using Nat.mul_le_mul_right (2*changeBound u S) len
      have price := Nat.mul_le_mul_left (2*grand u) le
      rw [highest,highest,Nat.succ_mul t]
      unfold charge changeBound
      omega
    · rw [faces,faces,Nat.succ_mul t]
      exact Nat.le_refl _
  | @renew y t prev r count ih =>
    obtain ⟨p,o⟩ := ih (by omega)
    refine ⟨(p.renew r wt count).mono ?_ ?_, o⟩
    · have le : faces u S t≤faces u S cap :=
        Nat.mul_le_mul_right (2*changeBound u S) (by omega)
      have price := Nat.mul_le_mul_left (2*grand u) le
      rw [highest,highest,Nat.succ_mul t]
      unfold charge
      omega
    · exact Nat.mul_le_mul_right _ (by omega)

#print axioms Run.sized
end WordSize


