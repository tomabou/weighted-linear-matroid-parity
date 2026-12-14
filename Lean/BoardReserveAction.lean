import BoardReserve
/-!
Each direct equality projection changes only one row or column and
makes its marked block forward. Other reserves are untouched.
-/
namespace PortChart.Exit.Reserve
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ForestLine.Executable ParityProjection BoardCalendar
open ForestLine (Touch)
variable {F P : Type} [Field F] {u : Input F P} {a b : Desk F P}
  {mark : Nat → Option Nat} {w : Books P} {i j k d x y r : Nat}
  (v : Reserve a mark w) (n : Network u a mark w)
include v n

theorem atOther {op : Op Nat} (patch : b.shelf.M = perform a.shelf.M op)
    (same : b.s.g.block = a.s.g.block) (md : mark (a.s.g.block op.y) = some op.d)
    (dead : b.s.g.role op.d = .minus)
    (outside : ∀ i, a.s.g.block i ≠ a.s.g.block op.y → b.s.g.role i = a.s.g.role i) :
    Reserve b mark w := by
  intro k mk d tag role i inside hit
  rw [same] at tag
  have ext : a.s.g.block (w.link k).1 ≠ a.s.g.block op.y := by
    intro eq
    rw [eq,md] at tag
    exact role ((congrArg b.s.g.role (Option.some.inj tag).symm).trans dead)
  have before : a.s.g.role d ≠ .minus := by
    rw [←outside d (fun eq => ext ((n.marks _ _ tag).2.1.symm.trans eq))]
    exact role
  have insideOff : i ≠ op.y := fun eq =>
    ext ((n.atKey mk inside).trans (congrArg _ eq))
  have stalkOff : w.stalk k ≠ op.y := fun eq =>
    ext ((n.stalk mk).2.1.symm.trans (congrArg _ eq))
  have keep (i j : Nat) (li : i ≠ op.y) (lj : j ≠ op.y) : b.shelf.M i j = a.shelf.M i j := by
    rw [patch]
    exact Classical.byContradiction fun nz => (ForestLine.CutShear.shifted nz).elim
      (fun e => lj e.1) (fun e => li e.1)
  rw [Touch,keep _ _ stalkOff insideOff,keep _ _ insideOff stalkOff] at hit
  exact v k mk _ tag before i inside hit

variable [IntModule P] [LE P] {sc : Scalars P}

theorem scrub (live : a.LiveState sc)
    (md : mark (a.s.g.block i) = some (a.s.entry i)) (direct : a.Direct i r) :
    Reserve (a.scrub i r) mark w := by
  exact v.atOther n (op:=a.clearOp i r) rfl rfl md
    (receiverMinus (a:=a) (x:=i) live direct.plus direct.parent) (fun _ _ => rfl)

theorem swing (md : mark (a.s.g.block i) = some i) (turn : a.s.Turning sc i r) :
    Reserve (a.swing i r) mark w := by
  have label : mark (a.s.g.block (a.s.entry i)) = some i := by rw [turn.marked.2];exact md
  refine v.atOther n (op:=a.operation i r) rfl rfl label ?_ ?_
  · change (a.s.reorient i).g.role i = .minus
    simp [Book.reorient]
  intro j off
  change a.s.g.block j ≠ a.s.g.block (a.s.entry i) at off
  rw [turn.marked.2] at off
  exact Book.Turning.outside off

#print axioms atOther
#print axioms swing
#print axioms scrub
end PortChart.Exit.Reserve
