import PortChartOpenRun
import PortChartEscrowLaunch

/-! Every exterior entry of the current shelf has the true signed height, even though permanently hidden sites use a proxy role. The sorted startup specialization reads endpoint prices directly, and the entire closure is proved on the real search runner. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {i j k l r t b d : Nat}


namespace Exit
open ForestLine.Executable (Book Desk Fork Cutout Clip)
open ParityProgressWitness (height)
open ParityPivotDual (col)
open ParityOptimal (pop_append dummy_price)
variable {a : Desk F P} {mark : Nat → Option Nat} {c : Cutout}

open PortWeighted (Started)
open PortLaunch (frontline desk)
open TensorBlocks (Table)
open ForestLine (Touch)
open ParityGuard (Outside)
variable {w : Books P} {D : Job F P} {T : Table} {y : Ctrl F P} {program : Cmd}
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

omit [DecidableEq F] [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P]
    [OrderedAdd P] in
theorem Escrow.exterior (h : Escrow sc u a mark w) (op : OpenEdges a)
    (state : a.LiveState sc) (hit : Touch a.shelf.M i j) (off : ParityGuard.Outside a.s.g i j) :
    a.s.g.h i=height w.sets w.cs w.p w.q i := by
  rcases op i j hit off with active|idle
  · exact h.ledger.prices i active
  exact h.passive i (ForestLine.Executable.Shelf.places state.sparse hit).1 idle

omit [DecidableEq F] [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P]
    [OrderedAdd P] in
theorem Escrow.edgeCost (h : Escrow sc u a mark w) (op : OpenEdges a)
    (state : a.LiveState sc) (hit : Touch a.shelf.M i j) (off : ParityGuard.Outside a.s.g i j) :
    a.s.g.h i + a.s.g.h j = w.p i+w.p j-sep w.sets w.q w.cs i j := by
  have apart : ∀ k∈w.cs,w.sets k i=true→w.sets k j=true→w.q k=0 :=
    fun k m xi xj=>False.elim (off (h.loc.block _ m _ _ xi xj))
  rw [h.exterior op state hit off,h.exterior op state hit.symm (Ne.symm off),Border.disjoint apart]
  unfold ParityProgressWitness.height;grind

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem openStart (u : Input F P) (sc : Scalars P) (T : Table) (y : Ctrl F P) :
    let s := frontline u sc T y
    Shield s.desk s.pool := by
  intro s i _ _ _
  by_cases live : s.desk.s.g.role i=.plus
  · exact .inl (decide_eq_true live)
  right
  have role : s.desk.s.g.role i=.idle := by
    simp only [s,frontline,desk,PortLaunch.load,PortLaunch.launchFrame] at live ⊢
    split <;> grind
  refine ⟨role,?_⟩
  intro x _ _ eq
  change x/2=i/2 at eq
  change i=x ∨ i∈[ForestLine.mate x]
  rw [List.mem_singleton]
  unfold ForestLine.mate
  omega

theorem openSearch (h : Started T program D y) :
    let s := frontline D.u D.sc T y
    let z := s.run.last
    let w := (initial D.u y).run s
    z.Armed D.sc (normalized D.u) D.u.rows (ends (graph D.u)) ∧
    Escrow D.sc D.u z.desk z.mark w ∧
    Shield z.desk z.pool ∧
    ∀ i j,Touch z.desk.shelf.M i j→ParityGuard.Outside z.desk.s.g i j→
      z.desk.s.g.h i+z.desk.s.g.h j=w.p i+w.p j-sep w.sets w.q w.cs i j := by
  obtain ⟨ar,esc,_⟩ := search h
  have sh := (openStart D.u D.sc T y).run (PortLaunch.launchArmed h)
  exact ⟨ar,esc,sh,fun _ _ hit off=>esc.edgeCost sh.openEdges ar.ready.live hit off⟩

#print axioms Escrow.edgeCost
#print axioms openSearch
end Exit
end PortChart
