import PortLaunchMeter

/-! The stride loop executes in the same fixed program; the bound already
includes the two tests and re-entry jumps. No assumption on any
post-startup low index register is required. -/
namespace PortLaunch
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart PortWeighted
open TensorBlocks (Table)
open StencilPort (header)

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {x y z : Ctrl F P} {D : Job F P} {t : Table} {p : Cmd}

set_option maxHeartbeats 1200000

theorem colsRun (sc : Scalars P) (u : Input F P)
    (dim : x.index (header t) = 64*u.n) (old : Meter x 0 y) :
    ∃ z, Runs sc u (readCols t) y z (u.n*261+1) ∧ Meter x u.n z := by
  have key (a : Nat) (w : Ctrl F P) (v : Meter x a w) :
      test w (.le (header t) 11) ↔ u.n ≤ a := by
    have := StencilQuiet.low t
    rw [test,v.same.ix _ (by omega),dim,v.wide]
    omega
  apply iterate (n:=u.n) (k:=259) (d:=.le (header t) 11) (body:=countCol)
    (sc:=sc) (u:=u) (Meter x) old
  · intro a lt w v
    exact ⟨fun q => (Nat.not_le.mpr lt) ((key _ _ v).mp q),countColRun sc u v⟩
  intro w v
  exact (key _ _ v).mpr (Nat.le_refl _)

#print axioms colsRun

end PortLaunch
