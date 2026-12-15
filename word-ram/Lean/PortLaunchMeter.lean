import PortLaunchWord

/-! Unary division of the live physical stride by its known
constant factor. Only low temporary registers are touched. -/
namespace PortLaunch
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart PortWeighted
open TensorBlocks (Table)
open StencilPort (header)

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {x y z : Ctrl F P} {n m n' : Nat} {D : Job F P} {t : Table} {p : Cmd}

set_option maxHeartbeats 1200000

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem Still.set (h : Still x y) {k : Nat} (lo : 10 ≤ k) (hi : k < 27) (i : Nat) :
    Still x (setI y k i) :=
  ⟨fun j q => (set_ne _ _ (by omega)).trans (h.ix _ q),h.field,h.value,h.result⟩

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem Still.refl (x : Ctrl F P) : Still x x := ⟨fun _ _ => rfl,rfl,rfl,rfl⟩

structure Meter (x : Ctrl F P) (n : Nat) (y : Ctrl F P) : Prop where
  same : Still x y
  cols : y.index 10 = n
  wide : y.index 11 = 64*n
  a : y.index 15 = 64

def seed : List Atom := [.lit 10 0,.lit 11 0,.lit 15 64]
def countCol := advance 11 15 ;;ₚ block [.inc 10]
def readCols (t : Table) := loop (.le (header t) 11) countCol

omit [DecidableEq F] [DecidableLE P] in
theorem startMeter (sc : Scalars P) (x : Ctrl F P) :
    Meter x 0 (after sc x seed) := by
  refine ⟨⟨?_,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
  intro k v
  simp only [after,seed,act,setI,put]
  repeat' first | split | omega

theorem countColRun (sc : Scalars P) (u : Input F P) (h : Meter x n y) :
    ∃ z, Runs sc u countCol y z 259 ∧ Meter x (n+1) z := by
  have f := advanceRun (i:=11) (j:=15) sc u y (by decide) (by decide) (by decide)
  rw [h.a] at f
  refine ⟨_,f.seq (straight _ _ _ [.inc 10]),?_,congrArg Nat.succ h.cols,?_,h.a⟩
  · repeat' apply Still.set (lo:=by decide) (hi:=by decide)
    exact h.same
  change y.index 11 + 64 = _
  rw [h.wide];omega

#print axioms Still.set
#print axioms Still.refl
#print axioms startMeter
#print axioms countColRun

end PortLaunch
