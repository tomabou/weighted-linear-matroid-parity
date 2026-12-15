import PortChartAmbientAt
import PortRawPath

/-! Operational link.  The actual raw returned permutation and legality
witnesses determine every active slot of the simultaneous pivot, with
no supplied inverse, image validity or post basis. -/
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

open PortBill (physical)
open PortPivotSeries (store)
open ParityPrice (Lex)
variable [IntModule P] [LE P] [DecidableLE P] [DecidableEq P] [Std.IsLinearOrder P]
  [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {h : Harvest F P} {u : Input F P} {sc : Scalars P} {s : FiveStore.Store F}
  {v : PortPrefix.Book F P} {x y : Ctrl F P} {r : PortRoster.Roster}
  {t : TensorBlocks.Table} {d : PortPivot.Bid} {resume : Nat} {B N : List Nat}
  (a : h.Contact sc u)

include a

theorem Harvest.Contact.installedCut
    (room : ∀i∈h.board.src++(h.board.beforeCols++h.board.T),i<PortBill.physical u.n)
    (installed : agrees (h.board.installed h.board.matching) M h.board.src
      (h.board.beforeCols++h.board.T)) :
    let b:=h.board
    PortRawPath.Cut u b.src (b.beforeCols++b.T) (b.X++b.C) (b.Y++b.T) ∧
      ∃f,Only M (b.X++b.C) (b.Y++b.T) f := by
  have p:=a.annotation
  have r : h.board.X++h.board.C⊆h.board.src := p.extendedCut.2.2.1
  have c : h.board.Y++h.board.T⊆h.board.beforeCols++h.board.T := p.extendedCut.2.2.2
  refine ⟨⟨⟨ParityAugment.disjoint p.plan.labels,?_⟩,r,c⟩,?_⟩
  · intro i m
    exact List.mem_range.mpr (room i (List.mem_append.mpr
      ((List.mem_append.mp m).imp (fun e=>r e) (fun e=>c e))))
  obtain ⟨f,one⟩:=a.installedOnly
  exact ⟨f,ParityAugment.transfer (fun _ hi _ hj=>installed _ (r hi) _ (c hj)) one⟩

theorem Harvest.Contact.postReplay
    (room : ∀i∈h.board.src++(h.board.beforeCols++h.board.T),i<PortBill.physical u.n)
    (installed : agrees (h.board.installed h.board.matching) (eval s) h.board.src
      (h.board.beforeCols++h.board.T))
    (ret : PortRawPath.Returned t u d S B N v s x r (h.board.X++h.board.C)
      (h.board.Y++h.board.T) xs resume y) :
    let b:=h.board
    let places:=pivotPositions b xs
    agrees (pad b.rows b.cols b.pivot) (view places (eval (store u.n s xs)))
      (rack b).rows (rack b).cols ∧
      Disjoint places ∧ ∀i∈(rack b).axes,slot places i<PortBill.physical u.n := by
  obtain ⟨_,_,replay⟩:=ret.actual
  dsimp only
  rw [replay.dense]
  exact a.annotation.rawPivot room installed ret.rows ret.cols ret.legal

#print axioms Harvest.Contact.installedCut
#print axioms Harvest.Contact.postReplay
end PortChart.Exit
