import ParityNo
import ParityFast
import ParityPenalty

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Deterministic validation of positive, padded and infeasibility witnesses. -/
namespace ParitySolver
open Lean.Grind ParityLayout ParityBud ParityBridge ParityCheck ParityNo
open ParityPenalty ParityFast
open ParityEnumerate

inductive Candidate (V F P J : Type) where
  | padded (U : Pairs V) (H : P) (B : Pairs V) (z : Data V V F P J) (rows : List V)
  | giveUp
  | odd
  | yes (B : Pairs V) (z : Data V V F P J)
  | no (U : Pairs V) (aux : V × V → Int) (B : Pairs V) (z : Data V V F Int J)

variable {V F P J : Type} [Field F] [DecidableEq F] [DecidableEq V] [DecidableEq J]
variable [IntModule P] [LE P] [DecidableLE P] [DecidableEq P]

/-- Outer none means rejection. An inner none means certified infeasibility. -/
def validate (A : V → V → F) (rs : List V) (G : Pairs V) (w : V × V → P) :
    Candidate V F P J → Option (Option (Pairs V))
  | .padded U H B z rows =>
    if (∀ e ∈ G, e ∉ U) ∧ ¬ H ≤ radius G w + radius G w ∧
       fastAccept A rs (G++U) (extend U w H) B z rows = true then
      some (decode G U w H B)
    else none
  | .giveUp => none
  | .odd => if rs.length % 2 = 1 then some none else none
  | .yes B z => if accept A rs G w B z then some (some B) else none
  | .no U aux B z =>
    if (∀ e ∈ G, e ∉ U) ∧ (∀ e ∈ G, aux e = 0) ∧
       accept A rs (G++U) aux B z = true ∧ 0 < price aux B then some none else none

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem checked (A : V → V → F) (rs : List V) (G : Pairs V) (w : V × V → P)
    (cand : Candidate V F P J) {out : Option (Pairs V)}
    (ok : validate A rs G w cand = some out) :
    Correct A rs G w out := by
  cases cand with
  | padded U H B z rows =>
    rw [validate] at ok
    split at ok
    next he =>
      cases ok
      have big : radius G w + radius G w < H := by have := he.2.1; grind
      exact one_call A rs G U B w H he.1 big z
        ((fast_iff A rs (G++U) (extend U w H) B z rows).mp he.2.2).2
    next => contradiction
  | giveUp => simp [validate] at ok
  | odd =>
    rw [validate] at ok
    split at ok
    next he => cases ok; exact odd_no A rs G he
    next => contradiction
  | yes B z =>
    rw [validate] at ok
    split at ok
    next he => cases ok; exact ParityCheck.sound A rs G w B z he
    next => contradiction
  | no U aux B z =>
    rw [validate] at ok
    split at ok
    next he =>
      cases ok
      exact accept_no A rs G U aux B z he.1 he.2.1 he.2.2.1 he.2.2.2
    next => contradiction

#print axioms checked
end ParitySolver
