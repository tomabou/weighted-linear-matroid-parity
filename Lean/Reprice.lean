import ParityImmRun

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Change the chart origin after one positive motion. Only sending
vertices and their parents use the integer chart. The physical prices
of non-senders need not change by the same amount.
-/
namespace Reprice
open Lean.Grind ParityGuard ParityUnits ParitySenderTrack
variable {Q : Type} [IntModule Q] {g : Frame Nat Nat Q}

theorem cancel (g : Frame Nat Nat Q) (x : Q) (i : Nat) (s : g.role i = .plus) :
    (advance g x).h i + x = g.h i := by
  simp only [advance,s,move]
  grind

variable {h : Frame Nat Nat Q} (u : Units g Nat) (x : Q)

theorem base_eq (i : Nat) (s : g.role i = .plus) :
    base (advance g x) (fun a => u.value (a+x)) (u.prev (g.block i)) =
    base g u.value (u.prev (g.block i)) := by
  cases h : u.prev (g.block i) with
  | none => rfl
  | some j =>
    change u.value ((advance g x).h j + x) = u.value (g.h j)
    rw [cancel g x j (u.parent i j s h).1]

section Change
variable {g' : Frame Nat Nat Q} (role : g'.role = g.role) (block : g'.block = g.block)
    (shift : ∀ i, g.role i = .plus → g'.h i = g.h i - x)

include shift in
theorem shifted (i : Nat) (s : g.role i = .plus) : g'.h i + x = g.h i := by
  rw [shift _ s]
  grind

include shift in
theorem origin (i : Nat) (s : g.role i = .plus) :
    base g' (fun a => u.value (a+x)) (u.prev (g.block i)) =
    base g u.value (u.prev (g.block i)) := by
  cases h : u.prev (g.block i) with
  | none => rfl
  | some j =>
    change u.value (g'.h j + x) = u.value (g.h j)
    rw [shifted x shift j (u.parent i j s h).1]

def changed : Units g' Nat where
  ls := u.ls
  owner := u.owner
  depth := u.depth
  value := fun a => u.value (a+x)
  prev := u.prev
  unit := u.unit
  privateLine := u.privateLine
  origin := u.origin
  parent := by rw [role,block]; exact u.parent
  ready := by
    intro i s
    rw [role] at s
    rw [block]
    have r := u.ready i s
    cases e : u.unit (g.block i) with
    | none =>
      rw [e] at r
      simpa only [shifted x shift i s] using r
    | some p =>
      rw [e] at r
      simp only [shifted x shift i s,origin u x shift i s]
      exact r

theorem price (i : Nat) (s : g.role i = .plus) :
    (changed u x role block shift).value (g'.h i) = u.value (g.h i) :=
  congrArg u.value (shifted x shift i s)

theorem changed_step (i : Nat) : step (changed u x role block shift) i = step u i := by
  unfold step
  rw [show (changed u x role block shift).unit = u.unit from rfl,block]
  cases u.unit (g.block i) <;> rfl

theorem changed_climb (n i : Nat) (xs : List Nat) :
    climb (changed u x role block shift) n i xs = climb u n i xs := by
  induction n generalizing i xs with
  | zero => rfl
  | succ n ih =>
    rw [climb,climb,show (changed u x role block shift).prev = u.prev from rfl,block]
    cases u.prev (g.block i) with
    | none => rfl
    | some r => exact ih _ _

theorem changed_track (i : Nat) : track (changed u x role block shift) i = track u i := by
  unfold track
  rw [changed_climb,block]
  rfl

theorem changed_root (i : Nat) : root (changed u x role block shift) i = root u i := by
  unfold root
  rw [changed_track,block]

end Change

def units : Units (advance g x) Nat :=
  changed u x rfl rfl (fun i s => by simp [advance,s,move])

theorem eq (i : Nat) (s : g.role i = .plus) :
    (units u x).value ((advance g x).h i) = u.value (g.h i) :=
  congrArg u.value (cancel g x i s)

theorem prev (k : Nat) : (units u x).prev k = u.prev k := rfl

theorem piece (k : Nat) : (units u x).unit k = u.unit k := rfl

theorem sends (k i : Nat) (p : Piece Nat u.ls) :
    ((units u x).unit k = some p ∧ Sends p i) ↔ (u.unit k = some p ∧ Sends p i) := by
  rfl

theorem step_eq (i : Nat) : step (units u x) i = step u i := by
  unfold step
  rw [piece]
  simp only [show (advance g x).block = g.block from rfl]
  cases u.unit (g.block i) <;> rfl

theorem climb_eq (n i : Nat) (xs : List Nat) : climb (units u x) n i xs = climb u n i xs := by
  induction n generalizing i xs with
  | zero => rfl
  | succ n ih =>
    rw [climb,climb]
    rw [prev,show (advance g x).block = g.block from rfl]
    cases u.prev (g.block i) with
    | none => rfl
    | some r => exact ih _ _

theorem track_eq (i : Nat) : track (units u x) i = track u i :=
  climb_eq u x _ _ _

theorem root_eq (i : Nat) : root (units u x) i = root u i :=
  congrArg (fun a : Nat × List Nat => g.block a.1) (track_eq u x i)

theorem way (v : Nat) (xs : List Nat) (i : Nat) :
    Way (units u x) v xs i ↔ Way u v xs i := by
  constructor
  · intro h
    induction h with
    | last s => exact .last s
    | next s e _ ih => exact .next s e ih
  · intro h
    induction h with
    | last s => exact .last s
    | next s e _ ih => exact .next s e ih

theorem root_iff (i k : Nat) : Root (units u x) i k ↔ Root u i k := by
  constructor
  · intro h
    induction h with
    | stop e => exact .stop e
    | up e _ ih => exact .up e ih
  · intro h
    induction h with
    | stop e => exact .stop e
    | up e _ ih => exact .up e ih

variable {G H : ParityBR.Graph Nat}
  (A : Atlas u G) (B : Atlas (units u x) H)
  (incoming : B.I = A.I) (outgoing : B.J = A.J)

include incoming outgoing in
theorem run_eq (i : Nat) : run B i = run A i := by
  simp only [run,arm,tail,track_eq,incoming,outgoing]

include incoming outgoing in
theorem path_eq (i j : Nat) :
    ParitySenderPair.path B i j = ParitySenderPair.path A i j := by
  rw [ParitySenderPair.path,ParitySenderPair.path,run_eq u x A B incoming outgoing,
    run_eq u x A B incoming outgoing]

#print axioms cancel
#print axioms base_eq
#print axioms shifted
#print axioms origin
#print axioms price
#print axioms changed_step
#print axioms changed_climb
#print axioms changed_track
#print axioms changed_root
#print axioms eq
#print axioms prev
#print axioms piece
#print axioms sends
#print axioms step_eq
#print axioms climb_eq
#print axioms track_eq
#print axioms root_eq
#print axioms way
#print axioms root_iff
#print axioms run_eq
#print axioms path_eq
end Reprice
