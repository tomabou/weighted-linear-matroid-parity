import PortChartReleaseInspect
import PortChartReleaseRelay

/-! Orientation is read off the old roster. Both endpoints survive.
Only the corresponding ordered physical entry (not its transpose in
unconstrained storage) is compared. -/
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

open ForestLine (Touch)
open PortRoster (Roster Slot Shows)
open PortClip (Live)
variable {rr:Roster} {p g:Nat}

theorem atSide {A : Shelf F} (v:A.Sparse) (m:p∈A.rows) (l:g∈A.cols)
    (u0:d∈A.rows) (v0:r∈A.cols)
    (post:eval s₁=FiveGraft.pivot (eval s) d r)
    (old:∀i∈A.rows,∀j∈A.cols,A.M i j=eval s i j)
    (dp:p≠d) (rg:g≠r) :
    eval s₁ p g=schur A.M d r p g ∧ schur A.M d r g p=0 := by
  have other : A.M g p=0:=Classical.byContradiction (fun n=>Shelf.noCross v (v.2 _ _ n).1 l)
  have cross : A.M d p=0:=Classical.byContradiction (fun n=>Shelf.noCross v m (v.2 _ _ n).2)
  constructor
  · rw [post,FiveGraft.pivot,ite_eq_right dp,ite_eq_right rg]
    simp only [schur,old p m g l,old d u0 g l,old d u0 r v0,old p m r v0]
  simp only [schur,other,cross,Field.div_eq_mul_inv];grind

theorem Trail.sensed (a:Station sc u X w) (mk:k∈w.cs)
    (tr:Trail u.n s (w.link k).1 (w.link k).2 (w.stalk k) s₁ j)
    (old:Realized X s) (roster:Shows (physical u.n) rr false X.desk.shelf.rows X.desk.shelf.cols)
    (lp:p<physical u.n) (touch:Touch X.desk.shelf.M p g)
    (rp:p∈shorter a.board.w k) (rg:g∈shorter a.board.w k)
    (bit:y.index 36=(if eval s₁ (target rr p g).1 (target rr p g).2=0 then 0 else 1)) :
    y.index 36≠0 ↔ Touch (retired (a.shiftBoard δ) k mk).M p g := by
  have v:=a.armed.ready.live.sparse
  have wh:=RebuildRetire.panel (s:=a.board) mk
  obtain ⟨ld,rest⟩:=List.nodup_cons.mp (wh.nodup_iff.mp a.board.w.labels)
  have lc:=(List.nodup_cons.mp rest).1
  have left0 (i) (h:i∈shorter a.board.w k) : i≠(w.link k).1 :=
    fun e=>ld (List.mem_cons_of_mem _ (show (w.link k).1∈shorter a.board.w k from e ▸ h))
  have right0 (i) (h:i∈shorter a.board.w k) : i≠(w.link k).2 :=
    fun e=>lc (show (w.link k).2∈shorter a.board.w k from e ▸ h)
  obtain ⟨hd,hr⟩:=links a mk
  rw [bit]
  change _ ↔ (if p∈shorter a.board.w k ∧ g∈shorter a.board.w k then schur X.desk.shelf.M
    (w.link k).1 (w.link k).2 p g else 0)≠0 ∨ (if g∈shorter a.board.w k ∧ p∈shorter a.board.w k
      then schur X.desk.shelf.M (w.link k).1 (w.link k).2 g p else 0)≠0
  rw [ite_eq_left (And.intro rp rg),ite_eq_left (And.intro rg rp)]
  rcases touch with first|second
  · obtain ⟨mp,mg⟩:=v.2 _ _ first
    obtain ⟨eq,eq'⟩:=atSide v mp mg hd hr tr.shift old.1 (left0 _ rp) (right0 _ rg)
    have addr:target rr p g=(p,g):=by simp [target,left,right,(roster.rows p lp).mpr mp]
    rw [addr,eq']
    simp [eq]
  obtain ⟨mg,mp⟩:=v.2 _ _ second
  obtain ⟨eq,eq'⟩:=atSide v mg mp hd hr tr.shift old.1 (left0 _ rg) (right0 _ rp)
  have on:Slot.rows false (rr p)≠true:=fun m=>Shelf.noCross v ((roster.rows p lp).mp m) mp
  have addr:target rr p g=(g,p):=by simp [target,left,right,on]
  rw [addr,eq']
  simp [eq]

abbrev parent (X:Frontline F P) (w:Books P) (k:Nat) := Station.father X.desk (w.stalk k)
abbrev gate (X:Frontline F P) (w:Books P) (k:Nat) := X.desk.s.entry (w.stalk k)

theorem survived (a:Station sc u X w) (mk:k∈w.cs) (pay:w.falling X.desk X.mark k=true)
    (cab:Cabinet X w) :
    Touch X.desk.shelf.M (parent X w k) (gate X w k) ∧
      parent X w k∈shorter a.board.w k ∧ gate X w k∈shorter a.board.w k := by
  let d:=w.stalk k
  let p:=parent X w k
  let g:=gate X w k
  have v:=a.armed.ready.live
  have sender : X.desk.s.g.role d=.plus := (a.flag mk pay).2
  have pred:X.desk.s.prev (X.desk.s.g.block d)=some p:=(a.returning mk pay).1
  have touch : Touch X.desk.shelf.M p g:=v.links _ _ sender pred
  obtain ⟨on,off⟩:=Shelf.places v.sparse touch
  have parentStep:=v.book.parent _ _ sender pred
  have no : X.desk.s.g.block p≠X.desk.s.g.block d := by
    intro m
    have lt:=parentStep.2.1
    rw [m] at lt
    exact Nat.lt_irrefl _ lt
  have ng : g≠d:=fun eq=>parentStep.2.2.1 ((congrArg X.desk.s.g.role eq).trans sender)
  refine ⟨touch,a.survives mk on (a.oldOutside mk no),a.survives mk off ?_⟩
  intro mem
  have kind : g=d ∨ g=w.tip k:=by
    change g=(w.link k).1 ∨ g=(w.link k).2 at mem
    unfold d Books.stalk Books.tip
    split <;> grind
  have at0:=kind.resolve_left ng
  have common:X.desk.s.g.block g=X.desk.s.g.block p:=by
    rw [at0]
    exact cab.kept.enclosed a.escrow.toNetwork v.sparse mk p (at0 ▸ touch.symm)
  exact no (common.symm.trans (v.book.entrance sender pred).2)

#print axioms atSide
#print axioms Trail.sensed
#print axioms survived
end PortEpoch.Physical.Schur
