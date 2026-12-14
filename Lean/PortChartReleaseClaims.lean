import PortChartReleaseRelay
import PortChartReleaseJournal
import PortCueClaims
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

open PortChart.Exit (Network)
open PortChart.Exit.Sweeper (Present Complete)
open ParityBud (ends)
open PortCue (ActiveClaims Anchors)
open FiveStoreLayout (record empty)
theorem hasPeer {L:List (Nat×Nat)} {f:Nat→Nat}
    (nd:(ends L).Nodup) (paired:∀e∈L,f e.1=f e.2)
    (hi:i∈ends L) : ∃l,l≠i ∧ f l=f i := by
  induction L with
  | nil => contradiction
  | cons p L ih =>
    obtain ⟨x,y⟩:=p
    have eq:f x=f y:=paired _ List.mem_cons_self
    obtain ⟨xx,h'⟩:=List.nodup_cons.mp nd
    have ne:x≠y:=fun m=>xx (List.mem_cons.mpr (.inl m))
    rcases List.mem_cons.mp hi with rfl|h
    · exact ⟨_,ne.symm,eq.symm⟩
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨_,ne,eq⟩
    exact ih (List.nodup_cons.mp h').2 (fun a b=>paired a (List.mem_cons_of_mem _ b)) h

theorem companion (a:Station sc u X w) (m:i∈X.desk.shelf.axes) :
    ∃l,l≠i ∧ X.desk.s.g.block l=X.desk.s.g.block i := by
  obtain ⟨nd,md,_⟩:=List.nodup_append.mp (a.rowOrder.nodup_iff.mp a.armed.ready.live.sparse.1)
  rcases List.mem_append.mp (a.rowOrder.mem_iff.mp m) with r|k
  · exact hasPeer nd a.escrow.whole r
  apply hasPeer md _ k
  intro e me
  obtain ⟨j,hj,rfl⟩:=List.mem_map.mp me
  exact a.escrow.inner _ hj

theorem survives (a:Station sc u X w) (mk:k∈w.cs) (pay:w.falling X.desk X.mark k=true)
    (yB:Y.desk.shelf.B=X.desk.shelf.B) (yN:Y.desk.shelf.N=X.desk.shelf.N)
    (yD:Y.desk.shelf.D=RebuildRep.D (retired (a.shiftBoard δ) k mk).w)
    (yE:Y.desk.shelf.E=RebuildRep.E (retired (a.shiftBoard δ) k mk).w)
    (on:i∈X.desk.shelf.axes) (hm:X.mark (X.desk.s.g.block i)=some d)
    (ne:d≠w.stalk k) : i∈Y.desk.shelf.axes := by
  have md : Y.desk.shelf.axes.Perm (retired a.board k mk).w.panel := by
    unfold Shelf.axes Shelf.rows Shelf.cols
    rw [yB,yN,yD,yE]
    exact RebuildRep.concat (s:=retired a.board k mk) a.armed.ready.table.part
  apply md.mem_iff.mpr
  apply a.survives mk on
  apply a.oldOutside mk
  exact fun same=>ne (Option.some.inj (hm.symm.trans ((congrArg X.mark same).trans (a.flag mk pay).1)))

variable (a:Station sc u X w) (mk:k∈w.cs) (pay:w.falling X.desk X.mark k=true)
    (yB:Y.desk.shelf.B=X.desk.shelf.B) (yN:Y.desk.shelf.N=X.desk.shelf.N)
    (yD:Y.desk.shelf.D=RebuildRep.D (retired (a.shiftBoard δ) k mk).w)
    (yE:Y.desk.shelf.E=RebuildRep.E (retired (a.shiftBoard δ) k mk).w)
    (keep:∀ i b,owns X.desk X.mark i b→b≠w.stalk k→owns Y.desk Y.mark i b)

include a mk pay yB yN yD yE
theorem Trail.present (tr:Trail u.n s (w.link k).1 (w.link k).2 (w.stalk k) s₁ j)
    (old:PortChart.Exit.Sweeper.Complete X s) : Present Y.desk s₁ := by
  have member:=PortChart.Exit.Sweeper.Evict.paired old.2 old.1.2
  exact (tr.change (dst:=fun i _=>i∈Y.desk.shelf.axes) member
    (fun _ _ h ne=>survives a mk pay yB yN yD yE h.1 h.2.2 ne)).1

include keep
theorem claims {J:FiveStoreLayout.Claims}
    (net:Network u Y.desk Y.mark (Station.forgetKey (w.tick X.desk X.mark δ) k))
    (prev:Anchors X.desk X.mark J) :
    Anchors Y.desk Y.mark (J.filter (fun p=>decide (p.1∉[w.stalk k]))) := by
  intro p mp
  obtain ⟨m,e⟩:=List.mem_filter.mp mp
  have ne:p.1≠w.stalk k:=(fun eq=>of_decide_eq_true e (List.mem_singleton.mpr eq))
  have old:=prev _ m
  obtain ⟨l,diff,block⟩:=companion a old.1.1
  have above:=(keep l p.1 ⟨diff,(congrArg X.mark block).trans old.1.2⟩ ne).2
  obtain ⟨hi,addr,_⟩:=net.marks _ _ above
  refine ⟨⟨hi,(congrArg Y.mark addr).trans above⟩,?_⟩
  intro v hv
  have item:=old.2 _ hv
  exact ⟨survives a mk pay yB yN yD yE item.1 item.2.2 ne,keep _ _ item.2 ne⟩

theorem journalClaims {V:PortPrefix.Book F P}
    (net:Network u Y.desk Y.mark (Station.forgetKey (w.tick X.desk X.mark δ) k))
    (prev:ActiveClaims X.desk X.mark (V.log.edits.foldl record empty)) :
    ActiveClaims Y.desk Y.mark
      ((journal V s (w.link k).1 (w.link k).2 (w.stalk k) j).log.edits.foldl record empty) := by
  simp only [journal,List.foldl_append]
  change ActiveClaims _ _ ((PortPulseRetire.ops F [w.stalk k]).foldl record (V.log.edits.foldl _ _))
  rw [PortCue.retireShape]
  exact ⟨claims a mk pay yB yN yD yE keep net prev.rows,
    claims a mk pay yB yN yD yE keep net prev.cols⟩

#print axioms hasPeer
#print axioms companion
#print axioms survives
#print axioms Trail.present
#print axioms claims
#print axioms journalClaims
end PortEpoch.Physical.Schur
