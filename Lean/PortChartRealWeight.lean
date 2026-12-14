import PortChartAccrued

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
open ParityPivotDual (col)

theorem Harvest.Sound.part (a : h.Sound sc u s w) :
    (ends (graph u)).Perm (h.board.B'++h.board.N') :=
  a.phase.base.armed.ready.table.part.trans a.annotation.labels.labels.live.symm

theorem Harvest.Sound.weight (a : h.Sound sc u s w) (mi : i∈ends (graph u)) :
    col h.board.rows h.board.signed i =
      col h.front.desk.shelf.rows h.ledger.p i := by
  let b := h.board
  have real : i ∈ b.B ++ b.N := a.phase.base.armed.ready.table.part.subset mi
  have before : i ∈ b.beforeRows ++ b.beforeCols := by
    simp only [Proposal.beforeRows,Proposal.beforeCols,List.mem_append] at real ⊢
    grind
  have off : i ∉ b.C := by
    have nd := (List.nodup_append.mp (ParityConnect.relabel a.annotation.labels).nd).2.2
    exact fun m=>nd i (List.mem_append_left _ (List.mem_append_left _ real)) i
      (List.mem_append_left _ m) rfl
  have eq : h.front.desk.shelf.rows.Perm b.beforeRows :=
    (swapOrder h.front.desk.shelf.D h.walk).append_left _
  have coeff : i∈b.src ↔ i∈h.front.desk.shelf.rows := by
    rw [Proposal.src,List.mem_append,←eq.mem_iff,or_iff_left off]
  change col b.rows b.signed i = col h.front.desk.shelf.rows b.a i
  have same : b.copied i=b.a i := a.capital.same i before
  simp only [Proposal.signed,Proposal.prices,col,ParityDecode.signed,coeff,same]
  split <;> grind

theorem Harvest.Sound.df1 (a : h.Sound sc u s w) :
    ∀ e∈graph u,col h.board.rows h.board.signed e.1 +
      col h.board.rows h.board.signed e.2 = tagged sc u e := by
  intro e m
  have l : e.1 ∈ ends (graph u) :=
    (split_dummy _).subset (List.mem_append_left _ (List.mem_map_of_mem m))
  have r : e.2 ∈ ends (graph u) :=
    (split_dummy _).subset (List.mem_append_right _ (List.mem_map_of_mem m))
  rw [a.weight l,a.weight r];exact a.phase.base.escrow.ff _ m

#print axioms Harvest.Sound.part
#print axioms Harvest.Sound.weight
#print axioms Harvest.Sound.df1
end PortChart.Exit
