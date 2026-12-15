import ParityRaw
import ParityBeginning
import ParityGrowthLift

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
The first collision from the actual input, allowing arbitrarily many
normal discoveries and price steps. A same-root result and a successful
exchange with nonzero remaining defect have different continuations.
-/
namespace ParityEncounter
open Lean.Grind ParityCode ParityPrice ParityPad ParityCollision ParityBud
  ParityDefect ParityLoop ParityBridge ParitySenderTrack ParitySenderPair
  ParityPriceDigits ParityHunt ParityGrowthSolve
variable {P F : Type} [IntModule P] [LE P] [DecidableLE P] [DecidableEq P]
  [Field F] [DecidableEq F] (u : Input F P) (sc : Scalars P)

inductive State (F P : Type) where
  | solved (a : Answer)
  | merge (t : ParityInit.Table Nat F) (z : Result P)
  | rebuild (t : ParityInit.Table Nat F) (z : Result P)
  | failed

def run : State F P :=
  if u.m % 2 = 1 then .solved none else
  match ParityBeginning.first u sc with
  | none => .failed
  | some t =>
    if defect t.B (lines u) = 0 then .solved (result u sc t.B) else
    match ParityGrowthSolve.run u sc t with
    | none => .failed
    | some z =>
      if ParityRaw.base u z.forest z.x = ParityRaw.base u z.forest z.y then .merge t z
      else if defect t.B (lines u) = 2 then .solved (result u sc (ParityRaw.basis u z t))
      else .rebuild t z

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {t : ParityInit.Table Nat F} {z : Result P}
  (v : ParityPriceEvent.Valid u sc t) (w : Certificate u sc t z)

theorem arrays : ParityRaw.Arrays u z.forest (ParityGrowthLift.panel u sc v w) :=
  ⟨rfl,rfl,rfl,fun _ => rfl,fun _ => rfl⟩

include v w in
theorem witness (diff : ¬ParityRaw.common u z) :
    ∃ c : Collision u t.B (ParityRaw.basis u z t) (Lex P),
      ParityInvariant.Trace u sc (drop P) c ∧ path c.atlas c.x c.y = ParityRaw.route u z := by
  let p := ParityGrowthLift.panel u sc v w
  have valid := ParityGrowthLift.valid u sc v w
  have meet := ParityGrowthLift.meet u sc v w
  have sub := ParityGrowthLift.path_in u sc v w
  have plain := ParityGrowthLift.plain u sc v w
  have prior := ParityGrowthLift.ledger u sc v w
  have a := arrays u sc v w
  have other : root p.units z.x ≠ root p.units z.y := by
    rw [ParityRaw.rooted a,ParityRaw.rooted a]
    exact diff
  have eq : path p.atlas z.x z.y = ParityRaw.route u z := ParityRaw.exact_route a
  rw [ParityRaw.basis,←eq]
  exact ⟨_,ParityBare.history plain valid meet other sub prior,rfl⟩

include v w in
theorem crossing (diff : ¬ParityRaw.common u z) :
    let B := ParityRaw.basis u z t
    Basis (matrix u) u.rows B ∧
    defect t.B (lines u) = defect B (lines u) + 2 ∧
    (∃ c : Collision u t.B B (Lex P), Nonempty (ParityInvariantCarry.Follow u sc (drop P) c)) ∧
    (defect t.B (lines u) = 2 → Approved u (result u sc B) ∧ u.right (result u sc B)) := by
  obtain ⟨c,tr,_⟩ := witness u sc v w diff
  obtain ⟨a,_,decr⟩ := update c v.basis
  refine ⟨a.1,decr,⟨c,ParityInvariantCarry.next tr v.basis⟩,?_⟩
  intro two
  obtain ⟨c',last⟩ := ParityInvariant.last tr v.basis two
  exact ParityLoop.exit sc (drop P) c' last v.basis (by omega)

def Pending (t : ParityInit.Table Nat F) (z : Result P) :=
  ParityPriceEvent.Valid u sc t ∧ 0 < defect t.B (lines u) ∧
    ParityGrowthSolve.run u sc t = some z ∧ Certificate u sc t z

def Report : State F P → Prop
  | .failed => False
  | .solved a => Approved u a ∧ u.right a
  | .merge t z => Pending u sc t z ∧ ParityRaw.common u z
  | .rebuild t z =>
    let B := ParityRaw.basis u z t
    Pending u sc t z ∧ ¬ ParityRaw.common u z ∧ Basis (matrix u) u.rows B ∧
    0 < defect B (lines u) ∧ defect t.B (lines u) = defect B (lines u)+2 ∧
    ∃ c : Collision u t.B B (Lex P), Nonempty (ParityInvariantCarry.Follow u sc (drop P) c)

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
    rw [ParityBeginning.first,a]
    dsimp only
    split
    next done =>
      obtain ⟨c⟩ := ParityDecode.first u _ _ (halves sc) v done
      exact ParityUnperturb.terminal (drop P) u sc c (project u sc)
    next nz =>
      have pos := Nat.pos_of_ne_zero nz
      obtain ⟨z,b,w⟩ := complete u sc even pos v
      rw [b]
      dsimp only
      have pre : Pending u sc t z := ⟨v,pos,b,w⟩
      split
      next common => exact ⟨pre,common⟩
      next diff =>
        have ex := crossing u sc v w diff
        split
        next two => exact ex.2.2.2 two
        next ne =>
          have := ex.2.1
          exact ⟨pre,diff,ex.1,by omega,ex.2.1,ex.2.2.1⟩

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

#print axioms arrays
#print axioms witness
#print axioms crossing
#print axioms progress
#print axioms sound
#print axioms never_fails
end ParityEncounter
