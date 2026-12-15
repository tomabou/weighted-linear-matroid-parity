import PortChartRoundPlanned
/-! A singleton contraction chosen by the normal resolver can cover only
an unmarked block. This does not assert anything about a forced recut. -/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable
open ParityDefect (defect)
open ParityBridge (Basis)
open PortPivot (normalized)
open Reopen Reopen.Gauge Reopen.Gauge.Heritage Reopen.Gauge.Mixed
open PortController (span)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
set_option maxRecDepth 7000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w : Books P}
  {xs routes : Nat→List Nat} {h : Harvest F P} {i j : Nat} {storage : Nat→Nat→List Nat}
variable {z : Frontline F P} {b : Books P} {k t d : Nat} {δ : Lex P}
open ParityGuard (Closed)
open ParityGuard ParityBud ParitySenderTrack BoardCalendar
open Station (forgetKey)
variable {l : Log F P} {q : Pocket F P} {r : Nat} {c : Cutout}

theorem ordinaryUnary {units : ParityUnits.Units s.desk.s.g Nat}
    (f : Fork units i j c) (paid : s.desk.route s.mark c = .fuse)
    (single : c.keys s.desk.s.g.block=[k]) : s.mark k=none := by
  have m:=f.root.2.1
  rw [single,List.mem_singleton] at m
  unfold Desk.route at paid
  simp only [single,m,List.length_cons,List.length_nil, Nat.zero_add, ↓reduceIte] at paid
  cases e : s.mark k with
  | none => rfl
  | some d =>
    rw [e] at paid
    dsimp only at paid
    split at paid <;> contradiction

theorem Station.chargedUnary (h : Station sc u s w)
    (hit : s.desk.meet=some (i,j)) (same : s.desk.ancestorAt i=s.desk.ancestorAt j)
    (paid : (w.fuse s i j t d).cs ≠ w.cs)
    (single : (s.desk.indexedFork i j).keys s.desk.s.g.block=[k]) : s.mark k=none := by
  apply ordinaryUnary (h.armed.ready.live.forkRead hit same) _ single
  unfold Books.fuse at paid
  cases e : s.desk.route s.mark (s.desk.indexedFork i j) with
  | fuse => rfl
  | swing | scrub => simp [e,Books.respond] at paid

#print axioms ordinaryUnary
#print axioms Station.chargedUnary
end PortChart.Exit
