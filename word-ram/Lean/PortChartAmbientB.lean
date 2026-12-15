import PortChartAmbientReplay
import ParityInvariantTriangle

/-! Every physically travelled label has precisely the side of
the actual extended target basis. In particular all real flags
identify the unextended updated normalized basis. -/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityBridge ParityInsertAug ParityPeelMixed ParityBud
  ParityNonzero PortChart.Logical PortSlotBijection ForestLine.Executable
  SlotReplay
open PortPivotSeries (ambient Legal)
open StencilClipSpec (agrees)
open StencilPivotQueue (Pairs)
open FiveStore (Mat eval)
set_option maxHeartbeats 2400000
set_option maxRecDepth 4900
set_option linter.unusedSectionVars false
variable {F Q P : Type} [Field F] [DecidableEq F] [IntModule Q] [LE Q] [LT Q]
  {b : Proposal F Q} {G : ParityBR.Graph Nat}
  {M : Mat F} {S : Labels} {xs : Pairs} {n i j : Nat}

open ParityConnectPivot (Exchange)
open PortController (grand)
open ParityPrice (Lex)

theorem Annotated.rowTravel (a : Annotated b G)
    (rp : (xs.map Prod.fst).Perm (b.X++b.C)) (cp : (xs.map Prod.snd).Perm (b.Y++b.T))
    (j : Nat) : (pivotPositions b xs j).row=true ↔ j∈b.target := by
  have p := a.plan.labels
  have exchange : Exchange b.src b.target (b.X++b.C) (b.Y++b.T) :=
    ⟨⟨_,ParityPeel.split_before p,ParityPeel.split_after p⟩,ParityPeel.outside p⟩
  obtain ⟨changeAt,_,outside⟩ := ParityInvariantTriangle.change exchange p.before j
  rw [pivotPositions,PortSlotExchange.side _ _ (rp.nodup_iff.mpr a.extendedCut.1)
    (cp.nodup_iff.mpr a.extendedCut.2.1),rp.mem_iff,cp.mem_iff,changeAt]
  simp only [Logical.initial,slot,decide_eq_true_eq,decide_eq_false_iff_not]
  grind only

theorem Annotated.realTravel (a : Annotated b G)
    (rp : (xs.map Prod.fst).Perm (b.X++b.C)) (cp : (xs.map Prod.snd).Perm (b.Y++b.T))
    (mj : j∈b.B++b.N) : (pivotPositions b xs j).row=decide (j∈b.B') := by
  apply Bool.eq_iff_iff.mpr
  rw [a.rowTravel rp cp,decide_eq_true_eq]
  have nd := a.layoutAll
  simp only [List.nodup_append,List.mem_append,Proposal.target,Proposal.rows] at nd mj ⊢
  grind

variable [IntModule P] [LE P] [DecidableLE P] [DecidableEq P] [Std.IsLinearOrder P]
  [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {h : Harvest F P} {u : Input F P} {sc : Scalars P}
  (a : h.Contact sc u)
  (rp : (xs.map Prod.fst).Perm (h.board.X++h.board.C))
  (cp : (xs.map Prod.snd).Perm (h.board.Y++h.board.T))
include a rp cp

theorem Harvest.Contact.rowAt (mj : j∈ends (graph u)) :
    (pivotPositions h.board xs j).row=decide (j∈h.board.B') :=
  a.annotation.realTravel rp cp (a.phase.base.armed.ready.table.part.subset mj)

theorem Harvest.Contact.evenRowAt (mj : j<grand u) :
    (pivotPositions h.board xs (2*j)).row=decide (2*j∈h.board.B') :=
  a.rowAt rp cp (bothEnds (PortLaunch.fullPair a.phase.even mj)).1

#print axioms Annotated.rowTravel
#print axioms Annotated.realTravel
#print axioms Harvest.Contact.rowAt
#print axioms Harvest.Contact.evenRowAt
end PortChart.Exit
