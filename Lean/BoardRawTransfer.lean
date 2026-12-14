import BoardRawLegs
/-!
An exterior entry of the newly opened state either already existed on
the exterior or came from the retiring bud. Both cases have a stored
height certificate. All newly activated interior sites are priced by
the old block's reserve. No claim is made about other hidden entries.
-/
namespace BoardCalendar
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable
  ParityBud RebuildGeometry RebuildLive RebuildRetire RebuildMachine RebuildBorderShape
  RebuildBorder RebuildDropDual RebuildGraftDual BoardWalk
open RebuildMove (bud tip)
open ForestLine (Touch)
variable {F P : Type} [Field F] [IntModule P] {s : Log F P}
  {b : RebuildLive.State F (Lex P)} {i j k g r e p t d : Nat} {m : k ∈ b.w.keys}
  {δ : Lex P} [LE P] {sc : Scalars P} {q : Tiles} {G : ParityBR.Graph Nat}
  {pool : Nat → Roster} {xs : Legs}

namespace Calibration
variable (u : Calibration s b k r g m sc δ)
  (lay : Inside q G b k g) (h : Thread (s.before b δ) b k g r m sc δ q pool e p xs)
local notation "Z" => (s.openArm b k m δ q pool r p xs)
local notation "Y" => (Log.openArm (s.before b δ) b k m δ q pool r p xs)
local notation "D" => (bud b.w k)
include u

theorem openedEdge (out : Outside (Z).desk.s.g i j) (touch : Touch (Z).desk.shelf.M i j) :
    BoardHeight.h b i = (Z).desk.s.g.h i := by
  rw [Thread.heights]
  rw [Thread.matrix] at touch
  have mi := u.chart.axes.mem_iff.mpr (insidePanel u.br.toExt (u.priced.axisTouch touch).1)
  by_cases center : s.desk.s.g.block i = s.desk.s.g.block D
  · exact u.center i mi center
  by_cases old : Touch b.M i j
  · have outside : s.desk.s.g.block i ≠ s.desk.s.g.block j := by
      intro same
      have diff : s.desk.s.g.block j ≠ s.desk.s.g.block D := fun eq => center (same.trans eq)
      exact out (by rw [Thread.status,Thread.status,ite_eq_right center,ite_eq_right diff,same])
    rw [←u.chart.matrix] at old
    exact u.edge.touch i j outside old
  have prior := (u.priced.byBud center touch old).1
  rw [←u.chart.matrix] at prior
  exact u.edge.touch i D center prior

include lay h
theorem sameOpen (ready : Partial (Y).desk sc) :
    (Z).Agrees (BoardHeight.h b) := by
  refine ⟨?_,fun _ _ => u.openedEdge⟩
  intro i cand
  have atY : (Y).desk.s.candidate i = true := by rw [Log.tintOpen];exact cand
  have mi := u.chart.axes.mem_iff.mpr (insidePanel u.br.toExt
    ((Thread.axes (xs:=xs) (pool:=pool) (q:=q) (p:=p) u.priced).mem_iff.mp
      (ready.bound _ atY)))
  rw [Thread.heights]
  by_cases center : s.desk.s.g.block i = s.desk.s.g.block D
  · exact u.center i mi center
  have old : (s.before b δ).desk.s.candidate i = true :=
    (h.exterior u.priced lay mi center).2.2.1.symm.trans atY
  exact u.edge.candidate i old

#print axioms openedEdge
#print axioms sameOpen
end Calibration
end BoardCalendar
