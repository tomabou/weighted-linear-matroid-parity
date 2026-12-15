import BoardExposure
/-!
A released block is charged at its exact ledger heights. The operational
clock, however, need only match that ledger at the release and at the
exterior coordinates. The auxiliary fully priced desk is a proof object.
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

structure Calibration (s : Log F P) (b : RebuildLive.State F (Lex P)) (k r g : Nat)
    (m : k ∈ b.w.keys) (sc : Scalars P) (δ : Lex P) : Prop where
  old : s.desk.LiveState sc
  current : (s.desk.bump δ).LiveState sc
  pos : 0 < δ
  chart : Charted s b
  neg : Negative s b k r g sc
  valid : RebuildPrices.Feasible b.w b.cs b.M b.p
  br : Border (retired b k m) b k
  part : (ends b.w.G).Perm (s.desk.shelf.B ++ s.desk.shelf.N)
  edge : (s.tick δ).Agrees (BoardHeight.h b)
  center : ∀ i ∈ s.desk.shelf.axes, s.desk.s.g.block i = s.desk.s.g.block (bud b.w k) →
    BoardHeight.h b i = (s.tick δ).desk.s.g.h i

namespace Calibration
variable (u : Calibration s b k r g m sc δ)
include u

theorem priced : Break (s.before b δ) b k r g m sc δ := by
  have back := Log.earlierEq u.edge
  refine ⟨back.live u.old,?_,u.pos,Log.earlierDisplays u.chart,?_,u.valid,u.br,u.part⟩
  · change ((s.before b δ).tick δ).desk.LiveState sc
    rw [Log.tickBack]
    exact u.edge.live u.current
  obtain ⟨n,x⟩ := u.neg.back
  have h := u.neg
  exact ⟨⟨h.top,h.block,h.single⟩,⟨n,back.reverse u.old.book x⟩,h.pa,h.entrance,h.inside,h.wall⟩

theorem backward : (s.desk.bump δ).s.ReverseAt sc (bud b.w k) := by
  have neg : ((s.before b δ).tick δ).desk.s.ReverseAt sc (bud b.w k) := u.priced.oldNegative
  rw [Log.tickBack] at neg
  obtain ⟨n,rev⟩ := neg
  exact ⟨n,u.edge.opposed.reverse (u.edge.live u.current).book rev⟩

#print axioms priced
#print axioms backward
end Calibration
end BoardCalendar
