import PortChartCapital

namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityBare ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
open ForestLine (Touch)
variable {F P : Type} {u : Input F P} {a : Desk F P} {s : Frontline F P}
  {mark : Nat → Option Nat} {w : Books P} {i j x y k : Nat} {d : Diary}
  {L H : List Nat}

open ParityBR ParityBRUnique ParitySenderCuts
variable {r t b : Nat} {c : Cutout} {xs : Nat→List Nat}

open SinglePortStart PortController ParityDefect
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] {sc : Scalars P}
  {z : Frontline F P} {v : Books P} {n m l : Nat}

variable [LT P] [Std.LawfulOrderLT P] {h : Harvest F P}

omit [DecidableLE P] [OrderedAdd P] [Std.LawfulOrderLT P] [LT P] in
theorem Books.slots (w : Books P) (paid:w.paidAll) (L : List Nat) :
    (w.retained L ++ w.replacements L).Perm w.cs := by
  have eq : w.replacements L = w.cs.reverse.filter
      (fun k => !(decide ((w.link k).1∉L))) := by
    apply List.filter_congr
    intro k mk
    have ne : w.q k ≠ 0 := fun e=>(paid k (List.mem_reverse.mp mk)).2 (by rw [e];exact Std.le_refl _)
    simp [ne]
  rw [eq]
  exact (ParityLayout.filter_split w.cs.reverse _).symm.trans (List.reverse_perm _)

def Harvest.Sound.annotation (a : h.Sound sc u s w) :
    Annotated h.board (h.ledger.reservedGraph h.front.desk) := by
  let e := a.phase.base.escrow
  let r := a.phase.base.armed.ready
  let v := r.live
  refine ⟨e.nextDual v.sparse h.walk,rfl,rfl,rfl,rfl,?_,
    a.cards.plan e r a.collision a.distinct,a.exact.2.2.2.2.2,e.unique,
    h.ledger.slots a.paid h.walk⟩
  have sub := v.onShelf (e.window v a.cards.openEdges) a.cards.ports a.collision a.distinct
  have cut := e.transaction v a.cards.openEdges a.cards.ports a.collision a.distinct
  exact e.layoutBoard v.sparse a.cards.secure a.cards.shape cut sub
    (a.cards.saved.walkWord v a.collision) (a.cards.oddPath e r a.collision a.distinct)

theorem Harvest.Sound.capital (a : h.Sound sc u s w) :
    Capital (normalized u) u.rows h.board := a.annotation.capital a.after

#print axioms Books.slots
#print axioms Harvest.Sound.capital
end PortChart.Exit
