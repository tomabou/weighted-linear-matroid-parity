import ForestReport

/-!
Finite singleton and contracted-block indices for an arbitrary pulse.
Only externally visible senders are marked plus. Interior hidden ports
may still move with a positive rate in the physical dual update.
-/
namespace ForestLine.Executable
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ParityBud ParityGuard
variable {F P : Type}

namespace Choice
variable (c : Choice)

def owner (u : Input F P) (k : Nat) := if c.uses k then slot u else k
def blockAt (u : Input F P) (x : Nat) := if c.group u x then slot u else x/2

def chart (u : Input F P) (t : ParityInit.Table Nat F) (s : Pulse P) : Frame Nat Nat (Lex P) where
  block := c.blockAt u
  pos x := decide (x ∈ c.rows u t)
  role x := if x ∈ s.R then .plus else if x/2 ∈ s.L then .idle else .minus
  h := s.h

def gateAt (u : Input F P) (s : Pulse P) (k : Nat) :=
  if k = slot u then bud u else if 2*k ∈ s.R then 2*k+1 else 2*k

variable [IntModule P] [DecidableEq P]

def prev (u : Input F P) (t : ParityInit.Table Nat F) (s : Pulse P) (k : Nat) :=
  if k = slot u then c.parent
  else if source t.B k then none
  else s.R.find? (fun i => decide (s.h i + s.h (gateAt u s k) = 0))

end Choice

variable {c : Choice} {u : Input F P} {t : ParityInit.Table Nat F} {s : Pulse P} {x : Nat}

theorem sender : (c.chart u t s).role x = .plus ↔ x ∈ s.R := by
  by_cases h : x ∈ s.R <;> by_cases i : x/2 ∈ s.L <;> simp [Choice.chart,h,i]

theorem ownerAt (h : x/2 ∈ ids u) : c.blockAt u x = c.owner u (x/2) := by
  obtain ⟨i,j⟩ := fresh h
  simp [Choice.blockAt,Choice.group,i,j,Choice.owner,Choice.inside]

theorem parentAt [IntModule P] [DecidableEq P] :
    c.prev u t s (slot u) = c.parent := ite_eq_left rfl

#print axioms sender
#print axioms ownerAt
#print axioms parentAt

end ForestLine.Executable
