import ForestNext
import ForestClock

/-!
Compute the panel axes, role signs, active cut directions and physical
height frame from the selected residual arms and the scan output lists.
All definitions in Choice use finite data only.
-/
namespace ForestLine.Executable
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ParityBud ParityGuard ParityClipRay ParityLayout ParityPriceMotion
variable {F P : Type} {u : Input F P}

namespace Choice
variable (c : Choice)

def slots (u : Input F P) (t : ParityInit.Table Nat F) :=
  if c.parent.isSome then [Post.pack t u (c.parent.getD 0)] else []

def rows (u : Input F P) (t : ParityInit.Table Nat F) := t.B ++ dr (c.slots u t)
def cols (u : Input F P) (t : ParityInit.Table Nat F) := t.N ++ dc (c.slots u t)

def group (u : Input F P) (x : Nat) :=
  c.inside x || (c.parent.isSome && decide (x=tip u ∨ x=bud u))

def duty (u : Input F P) (R L : List Nat) (x : Nat) : Role :=
  if decide (x ∈ R) || c.zone u none x then .plus
  else if x/2 ∈ L then .idle else .minus

def frameAt (u : Input F P) (t : ParityInit.Table Nat F)
    (R L : List Nat) (h : Nat → Lex P) : Frame Nat (Option Nat) (Lex P) where
  block x := if c.group u x then none else some (x/2)
  pos x := decide (x ∈ c.rows u t)
  role := c.duty u R L
  h := h

variable [Field F] [DecidableEq F]

def velocity (u : Input F P) (t : ParityInit.Table Nat F) (R L : List Nat) (x : Nat) : Role :=
  if c.zone u none x || decide (x/2 ∈ cuts u t) then .idle else c.duty u R L x

def direction (u : Input F P) (t : ParityInit.Table Nat F) (k : Nat) : Role :=
  if decide (k ∈ cuts u t) && c.uses k then .idle else .minus

variable [IntModule P] [LE P] [DecidableLE P] [DecidableEq P]

def delta (u : Input F P) (sc : Scalars P) (t : ParityInit.Table Nat F) (z : Result P)
    (R L : List Nat) (h : Nat → Lex P) :=
  Clock.delta (c.frameAt u t R L h) (c.table u t z) sc (c.rows u t) (c.cols u t)
end Choice

variable [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z} {q : Post w} {c : Choice}

namespace Readout
variable (h : Readout c q)
include h

theorem slots : c.slots u t = q.ds.map q.pairAt := by
  rw [Choice.slots,h.parent]
  cases pr : q.parent with
  | none => rw [q.noSlots pr]; rfl
  | some r => rw [q.slotsOf pr]; rfl

theorem rows : c.rows u t = t.B ++ dr (q.ds.map q.pairAt) := by
  rw [Choice.rows,h.slots]

theorem cols : c.cols u t = t.N ++ dc (q.ds.map q.pairAt) := by
  rw [Choice.cols,h.slots]

theorem group (x : Nat) : c.group u x = true ↔ q.grouped x := by
  rw [Choice.group,h.mask,h.parent]
  cases pr : q.parent <;> simp [ForestLine.mask,Post.grouped,pr]

theorem interior (x : Nat) : c.zone u none x = true ↔ q.interior x := by
  rw [h.zone,←q.inSlot,Post.area,Post.cutId,ite_eq_left rfl]

theorem duty (R L : List Nat) : c.duty u R L = q.duty (fun x => x ∈ R) L := by
  funext x
  have p : (decide (x ∈ R) || c.zone u none x) = true ↔ q.positive (fun x => x ∈ R) x := by
    rw [Bool.or_eq_true,decide_eq_true_eq,h.interior]
    rfl
  rw [Choice.duty,Post.duty]
  split <;> split <;> grind

theorem velocity (R L : List Nat) : c.velocity u t R L = q.vertex (fun x => x ∈ R) L := by
  funext x
  have p : (c.zone u none x || decide (x/2 ∈ cuts u t)) = true ↔ q.covered x := by
    rw [Bool.or_eq_true,decide_eq_true_eq,h.interior]
    rfl
  rw [Choice.velocity,h.duty,Post.vertex]
  split <;> split <;> grind

theorem direction : c.direction u t = q.turn := by
  funext k
  have p : (decide (k ∈ cuts u t) && c.uses k) = true ↔ k ∈ q.zs := by
    rw [q.stillIff,Bool.and_eq_true,decide_eq_true_eq,Choice.uses,decide_eq_true_eq,h.chosen.lines]
    rfl
  rw [Choice.direction,Post.turn]
  split <;> split <;> grind

open Classical in
theorem frameAt (R L : List Nat) :
    c.frameAt u t R L q.reduced = q.front (fun x => x ∈ R) L := by
  have b : (fun x => if c.group u x then none else some (x/2)) =
      (q.front (fun x => x ∈ R) L).block := by
    funext x
    have p := h.group x
    change (if c.group u x then none else some (x/2)) =
      (if q.grouped x then none else some (x/2))
    split <;> split <;> grind
  rw [Choice.frameAt,h.rows,h.duty,b]
  rfl
#print axioms slots
#print axioms rows
#print axioms cols
#print axioms group
#print axioms interior
#print axioms duty
#print axioms velocity
#print axioms direction
#print axioms frameAt

end Readout
end ForestLine.Executable
