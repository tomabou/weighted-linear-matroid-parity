import PortChartPageChange
import PortChartContactLibrary
import BoardPagePad

namespace PortChart.Exit.Page
open Lean.Grind ParityCode ParityPrice ParityBud ParityConnectGate ParityPeelPass
  ParityShieldRound ParityShieldCarry ForestLine.Executable
open ForestLine (Touch)
open Reopen Reopen.Gauge Reopen.Gauge.Heritage Reopen.Gauge.Mixed
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7100
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w : Books P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {h : Harvest F P}
  {k l i j x y : Nat} {L : List Nat}
open ParityBRUnique (holes)
open ParityBR (Unique)
open ParityLayout ParityBridge PortPivot
variable {V₀ V₁ X Y : List Nat} {z v : Nat}


theorem priorDummy (h : Harvest F P) :
    (h.front.desk.shelf.D++h.front.desk.shelf.E).Perm (dummy h.board) :=
  ((swapOrder h.front.desk.shelf.D h.walk).append
    (swapOrder h.front.desk.shelf.E h.walk)).trans (grouping _ _ _ _)

theorem nonDummy (a : h.Contact sc u) (mi : i∈ends (graph u)) :
    i∉dummy h.board := by
  have sub : i∈h.board.B++h.board.N := a.phase.base.armed.ready.table.part.subset mi
  have n := (List.nodup_append.mp a.annotation.layoutAll).1
  intro bad
  simp only [dummy,deleted,List.mem_append] at bad
  have m := (List.nodup_append.mp n).2.2
  have l := (List.nodup_append.mp (List.nodup_append.mp n).1).2.2
  simp only [List.mem_append] at m l sub
  grind

theorem prior (a : h.Contact sc u) (mk : k∈h.board.new) (mz : z∈ends (graph u))
    (hz : z∈L) (sl : Slice u h.front h.ledger k L)
    (un : Unique (h.ledger.wires h.front.desk) (holes L z))
    (all : ∀ j∈h.front.desk.shelf.D++h.front.desk.shelf.E,h.ledger.sets k j=true → j∈L) :
    ∃ V₀ V₁, (L.erase z).Perm (V₀++V₁) ∧ Before a.annotation k V₀ V₁ := by
  have old := a.annotation.all.subset (List.mem_append_right _ mk)
  have nd := (List.nodup_cons.mp sl.nd).2
  obtain ⟨A,B,perm,hits⟩ := ParityInvariantTriangle.split (fun i=>decide (i∈h.board.beforeRows)) (L.erase z)
  have sub : A++B ⊆ h.front.desk.shelf.axes :=
    fun _ m=>sl.axis (List.mem_of_mem_erase (perm.symm.subset m))
  have out := List.Subset.trans sub ((decks h).1.append (decks h).2).subset
  have eq : (fun i=>i∈A++B) = holes L z := by
    funext i
    exact propext (perm.mem_iff.symm.trans (nd.mem_erase_iff.trans and_comm))
  refine ⟨A,B,perm,?_,?_,?_,?_,?_,perm.nodup_iff.mp (nd.erase z),?_,?_⟩
  · rw [a.annotation.cs]; exact old
  · rw [a.annotation.q]; exact a.paid k old
  · exact fun i m=>of_decide_eq_true (hits.1 i m)
  · intro i m
    exact (List.mem_append.mp (out (List.mem_append_right _ m))).resolve_left
      (of_decide_eq_false (hits.2 i m))
  · intro i m
    rw [a.annotation.S]
    exact (h.ledger.oldZone (a:=h.front.desk) (sub m) k).trans
      (sl.inner _ (List.mem_of_mem_erase (perm.symm.subset m)))
  · rw [←eq] at un
    have uni := h.ledger.sameUnique (a:=h.front.desk) sub un
    rw [eq] at uni
    refine ⟨A++B,[],.removed hz uni (fun i=>Iff.of_eq (congrFun eq i)),List.Perm.refl _,?_⟩
    simp
  intro i m yes
  have ax : i∈h.front.desk.shelf.axes :=
    ((decks h).1.append (decks h).2).symm.subset (by
      simp only [Proposal.beforeRows,Proposal.beforeCols,List.mem_append]
      simp only [dummy,deleted,List.mem_append] at m
      grind)
  rw [a.annotation.S] at yes
  have mask := (h.ledger.oldZone (a:=h.front.desk) ax k).symm.trans yes
  exact perm.subset (nd.mem_erase_iff.mpr
    ⟨fun same=>nonDummy a mz (same ▸ m),all i ((priorDummy h).symm.subset m) mask⟩)

#print axioms priorDummy
#print axioms nonDummy
#print axioms prior
end PortChart.Exit.Page
