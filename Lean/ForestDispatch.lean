import ForestCompute

/-!
A deterministic input runner, extended through the first ordinary
merge. The two suspension variants are explicit. In particular a
successful merge is not reported as an optimum or an augmentation.
-/
namespace ForestLine.Executable
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ParitySenderTrack ParityGrowthLift ParityGrowthFork ParityPricePlain
variable {F P : Type}

inductive State (F P : Type) where
  | solved (a : Answer)
  | rebuild (t : ParityInit.Table Nat F) (z : Result P)
  | merged (t : ParityInit.Table Nat F) (z : Result P) (c : Choice)
      (matrix : Nat → Nat → F) (prices : Nat → Lex P) (send idle : List Nat)
  | failed

variable [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  (u : Input F P) (sc : Scalars P)

def run : State F P :=
  match ParityEncounter.run u sc with
  | .solved a => .solved a
  | .rebuild t z => .rebuild t z
  | .merge t z =>
    let c := select u z
    let b := c.result u t z
    .merged t z c (c.table u t z) (c.signed u t z) b.1 b.2
  | .failed => .failed

variable [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]

def Report : State F P → Prop
  | .solved a => ParityEncounter.Report u sc (.solved a)
  | .rebuild t z => ParityEncounter.Report u sc (.rebuild t z)
  | .merged t z c M p R L =>
    ParityEncounter.run u sc = .merge t z ∧
    ∃ w : Certificate u sc t z, ∃ q : Post w, Readout c q ∧ q.Physical ∧
      M = q.table ∧ p = q.signed ∧ (R,L) = q.result ∧ q.Final R L ∧
      q.Strict (fun x => x ∈ R) L
  | .failed => False

theorem progress : Report u sc (run u sc) := by
  have h := ParityEncounter.progress u sc
  rw [run]
  cases e : ParityEncounter.run u sc with
  | merge t z =>
    obtain ⟨w,q,c,p⟩ := computes e
    refine ⟨e,w,q,c,p,c.table,c.signed,?_,?_,?_⟩
    · exact c.result
    · rw [c.result]; exact p.final
    rw [c.result]; exact p.closed
  | _ => rw [e] at h; exact h

theorem neverFails : run u sc ≠ .failed := by
  intro h
  have r := progress u sc
  rw [h] at r
  exact r

theorem solves (a : Answer) (h : run u sc = .solved a) : u.right a := by
  have r := progress u sc
  rw [h] at r
  exact r.2
#print axioms progress
#print axioms neverFails
#print axioms solves

end ForestLine.Executable
