import ParityRapid

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-!
A total, executable first-stage procedure. No forest or price oracles.
'pending' is explicit, separate from an infeasibility answer.
-/
namespace ParityBeginning
open Lean.Grind ParityCode ParityPrice ParityPad ParityCollision ParityBud
  ParityPriceEvent ParityDefect ParityLoop ParityBridge ParityRapid

variable {P F : Type} [IntModule P] [LE P] [DecidableLE P] [DecidableEq P]
  [Field F] [DecidableEq F] (u : Input F P) (sc : Scalars P)

inductive Status (F P : Type) where
  | solved (a : Answer)
  | reveal (t : ParityInit.Table Nat F) (δ : Lex P)
  | more (t : ParityInit.Table Nat F) (δ : Lex P) (pair : Nat × Nat)
  | failed

def first := ParityInit.greedy (matrix u) u.rows (ends (lines u))
    (ParityDecode.cost (weight u sc) (half sc))

def run : Status F P :=
  if u.m % 2 = 1 then .solved none else
  match first u sc with
  | none => .failed
  | some t =>
    if defect t.B (lines u) = 0 then .solved (result u sc t.B) else
    match ParityPriceRun.step u sc t with
    | none => .failed
    | some δ =>
      match choose u sc t δ with
      | none => .reveal t δ
      | some p =>
        if defect t.B (lines u) = 2 then .solved (result u sc (basis t p))
        else .more t δ p

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

def Report : Status F P → Prop
  | .failed => False
  | .solved a => Approved u a ∧ u.right a
  | .reveal t δ =>
    Valid u sc t ∧ Event u sc t δ ∧ 0 < defect t.B (lines u) ∧
    ¬ ParityGrowthEvent.Direct u sc t δ ∧
    (∃ i j, i ∈ t.B ∧ j ∈ t.N ∧ i/2 ≠ j/2 ∧
      ParityGuard.Converging (ParityPriceDigits.initial u sc t.B) i j ∧
      (graph u sc t δ).edge i j)
  | .more t δ p =>
    let B := basis t p
    Valid u sc t ∧ Event u sc t δ ∧ Basis (matrix u) u.rows B ∧
    0 < defect B (lines u) ∧ defect t.B (lines u) = defect B (lines u)+2 ∧
    ∃ z : Collision u t.B B (Lex P), Nonempty (ParityInvariantCarry.Follow u sc (drop P) z)

/-- No legality hypothesis on the input is needed for the padded construction. -/
theorem progress : Report u sc (run u sc) := by
  rw [run]
  split
  next h =>
    have a := odd u h
    exact ⟨a,sound u a⟩
  next h =>
    have even : u.m%2 = 0 := by omega
    obtain ⟨t,a,v,_⟩ := ParityDecode.start u sc (drop P) (weight u sc) (half sc)
      (halves sc) (project u sc) even
    rw [first,a]
    dsimp only
    split
    next done =>
      obtain ⟨z⟩ := ParityDecode.first u _ _ (halves sc) v done
      exact ParityUnperturb.terminal (drop P) u sc z (project u sc)
    next nz =>
      have pos := Nat.pos_of_ne_zero nz
      obtain ⟨δ,b,e⟩ := ParityPriceRun.found u sc even pos v
      rw [b]
      dsimp only
      cases g : choose u sc t δ with
      | none =>
        refine ⟨v,e,pos,?_,contact u sc v e⟩
        rw [←exists_iff u sc e,g]; simp
      | some p =>
        obtain ⟨i,j⟩ := p
        have w := ParityRapid.advance u sc v e g
        dsimp only
        split
        next two => exact w.2.2.2 two
        next ne =>
          have := w.2.1
          exact ⟨v,e,w.1,by omega,w.2.1,w.2.2.1⟩

theorem sound {a : Answer} (ok : run u sc = .solved a) :
    Approved u a ∧ u.right a := by
  have h := progress u sc
  rw [ok] at h
  exact h

theorem never_fails : run u sc ≠ .failed := by
  intro h
  have := progress u sc
  rw [h] at this
  exact this

#print axioms progress
#print axioms sound
#print axioms never_fails
end ParityBeginning
