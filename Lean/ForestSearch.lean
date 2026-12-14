import ForestReport

/-!
Second-collision prefix execution. This prefix always returns on input;
it may suspend for a post-exchange rebuild or at a fresh collision.
Only a solved answer carries an optimality conclusion.
-/
namespace ForestLine.Executable
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
variable {F P : Type}

structure Ticket (F P : Type) where
  t : ParityInit.Table Nat F
  z : Result P
  b : Capture P

inductive Stage (F P : Type) where
  | solved (a : Answer)
  | rebuild (t : ParityInit.Table Nat F) (z : Result P)
  | collision (entry : Ticket F P)
  | failed

variable [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  (u : Input F P) (sc : Scalars P)

def search : Stage F P :=
  match ParityEncounter.run u sc with
  | .solved a => .solved a
  | .rebuild t z => .rebuild t z
  | .merge t z =>
    match second u sc t z with
    | some b => .collision ⟨t,z,b⟩
    | none => .failed
  | .failed => .failed

variable [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]

structure Certified (e : Ticket F P) : Prop where
  pending : ParityEncounter.Pending u sc e.t e.z
  same : ParityRaw.common u e.z
  executed : second u sc e.t e.z = some e.b
  post : ∃ q : Post pending.2.2.2,
    Readout (select u e.z) q ∧ q.Physical ∧ q.Collision (select u e.z) e.b

def Check : Stage F P → Prop
  | .solved a => ParityEncounter.Report u sc (.solved a)
  | .rebuild t z => ParityEncounter.Report u sc (.rebuild t z)
  | .collision e => ParityEncounter.run u sc = .merge e.t e.z ∧ Certified u sc e
  | .failed => False

theorem pendingCollision {t : ParityInit.Table Nat F} {z : Result P}
    (h : ParityEncounter.Pending u sc t z) (even : u.m % 2 = 0)
    (same : ParityRaw.common u z) :
    ∃ b, second u sc t z = some b ∧ Certified u sc ⟨t,z,b⟩ := by
  obtain ⟨q,x⟩ := selected h.1 h.2.2.2 same
  have c := readout x
  let s := Executable.start u t z (select u z)
  obtain ⟨b,r,tr⟩ := Post.total h.1 c even h.2.1 (s.L.length+1)
    (.seed h.1 c) (Nat.lt_succ_self _)
  exact ⟨b,r,h,same,r,q,c,q.physical h.1 x.ready,Post.resultAt h.1 c tr⟩

theorem checked : Check u sc (search u sc) := by
  have h := ParityEncounter.progress u sc
  rw [search]
  cases e : ParityEncounter.run u sc with
  | merge t z =>
    rw [e] at h
    obtain ⟨b,eq,cert⟩ := pendingCollision u sc h.1 (mergeEven e) h.2
    simp only [eq]
    exact ⟨e,cert⟩
  | _ => rw [e] at h; exact h

theorem successful : search u sc ≠ .failed := by
  intro fail
  have h := checked u sc
  rw [fail] at h
  exact h

theorem optimal (a : Answer) (solved : search u sc = .solved a) : u.right a := by
  have h := checked u sc
  rw [solved] at h
  exact h.2

#print axioms pendingCollision
#print axioms checked
#print axioms successful
#print axioms optimal

end ForestLine.Executable
