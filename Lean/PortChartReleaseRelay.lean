import PortChartReleaseApplied
import BoardChronicleHandoff

/-! The physical row and column are the actual old dummy at the
attained clock event. The shortened table agrees with the reheaded
turnstile even on the nonterminal hot/recut path. -/
namespace PortEpoch.Physical.Schur
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open StencilPivotCursor (key Stable)
open PortScanArena (lift liftRun Arena limit)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live)
open PortFreshBank (top)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {t : Table} {u : Input F P} {x y z : Ctrl F P}
  {N R d r c k i j : Nat} {s s₁ s₂ : Store F}

open PortChart.Exit (owns RoundState Station Books Cabinet)
open PortChart.Exit.Sweeper (Match Realized)
open PortOwnership (Rules Owned)
open ForestLine.Executable (Desk Frontline Shelf)
open ParityPrice (Lex)
open RebuildRetire (shorter retired)
open ParityBud (schur)
variable {sc:Scalars P} {X Y : Frontline F P} {w:Books P} {δ : Lex P}


theorem links (a : Station sc u X w) (mk:k∈w.cs) :
    (w.link k).1∈X.desk.shelf.rows ∧ (w.link k).2∈X.desk.shelf.cols := by
  obtain ⟨rows,cols⟩:=RebuildRep.order (RebuildRetire.ext (s:=a.board) mk)
  refine ⟨List.mem_append_right _ ?_,List.mem_append_right _ ?_⟩
  · rw [a.escrow.layout.1];exact rows.mem_iff.mpr (List.mem_cons_self)
  rw [a.escrow.layout.2];exact cols.mem_iff.mpr (List.mem_cons_self)

theorem hit (a:Station sc u X w) (cab:Cabinet X w)
    (mk:k∈w.cs) (old:Realized X s) :
    eval s (w.link k).1 (w.link k).2≠0 := by
  obtain ⟨hd,hr⟩:=links a mk
  rw [←old.1 _ hd _ hr]
  exact (a.sealed cab mk).1

theorem Trail.relay (a:Station sc u X w) (mk:k∈w.cs)
    (tr:Trail u.n s (w.link k).1 (w.link k).2 (w.stalk k) s₁ j)
    (old:Realized X s) (yB:Y.desk.shelf.B=X.desk.shelf.B)
    (yN:Y.desk.shelf.N=X.desk.shelf.N)
    (yD:Y.desk.shelf.D=RebuildRep.D (retired (a.shiftBoard δ) k mk).w)
    (yE:Y.desk.shelf.E=RebuildRep.E (retired (a.shiftBoard δ) k mk).w)
    (yM:Y.desk.shelf.M=(retired (a.shiftBoard δ) k mk).M)
    (keep:∀ i b,owns X.desk X.mark i b→b≠w.stalk k→owns Y.desk Y.mark i b) :
    Realized Y s₁ := by
  let q:=retired (a.shiftBoard δ) k mk
  have md : Y.desk.shelf.axes.Perm (shorter a.board.w k) := by
    unfold Shelf.axes Shelf.rows Shelf.cols
    rw [yB,yN,yD,yE]
    exact RebuildRep.concat (s:=q) a.armed.ready.table.part
  have whole:=RebuildRetire.panel (s:=a.board) mk
  have labels:=whole.nodup_iff.mp a.board.w.labels
  obtain ⟨ld,rest⟩:=List.nodup_cons.mp labels
  have lc:=(List.nodup_cons.mp rest).1
  obtain ⟨rows,cols⟩:=RebuildRep.order (RebuildRetire.ext (s:=a.board) mk)
  obtain ⟨hd,hr⟩:=links a mk
  refine tr.realized old hd hr ?_ ?_ ?_ keep
  · intro i hi
    refine ⟨?_,fun h=>ld (List.mem_cons_of_mem _ (show (w.link k).1∈shorter a.board.w k from h ▸ md.mem_iff.mp (List.mem_append_left _ hi)))⟩
    rw [Shelf.rows,yB,yD] at hi
    rcases List.mem_append.mp hi with m|m
    · exact List.mem_append_left _ m
    apply List.mem_append_right
    rw [a.escrow.layout.1]
    exact rows.mem_iff.mpr (List.mem_cons_of_mem _ m)
  · intro i hi
    refine ⟨?_,fun h=>lc (show (w.link k).2∈shorter a.board.w k from h ▸ md.mem_iff.mp (List.mem_append_right _ hi))⟩
    rw [Shelf.cols,yN,yE] at hi
    rcases List.mem_append.mp hi with m|m
    · exact List.mem_append_left _ m
    apply List.mem_append_right
    rw [a.escrow.layout.2]
    exact cols.mem_iff.mpr (List.mem_cons_of_mem _ m)
  intro i hi b hb
  rw [yM]
  exact ite_eq_left ⟨md.mem_iff.mp (List.mem_append_left _ hi),md.mem_iff.mp (List.mem_append_right _ hb)⟩

#print axioms links
#print axioms hit
#print axioms Trail.relay
end PortEpoch.Physical.Schur
