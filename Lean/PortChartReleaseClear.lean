import PortChartReleaseBroom
import PortChartReleaseTouch

/-! Clear both retired roster tags and physically probe the surviving
parent–gate cell. One matrix entry is read; its orientation is supplied by
the persistent roster, not an uncharged test on the represented table. -/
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
open PortRoster (Roster Shows Encoded)
variable {rr:Roster} {p g:Nat}

def clearRead (t:Table) := eraseBoth t ;;ₚ inspect t
def clearFee (t:Table) (n:Nat) := 98*physical n+82+inspectFee t n

structure Cleared (t:Table) (u:Input F P) (s:Store F) (rr:Roster)
    (x y:Ctrl F P) : Prop where
  live : Live t u s y
  layout : PortRoster.Layout t u y
  roster : Encoded t u rr y
  keep : ∀ i,(i<7 ∨ i=9 ∨ (24≤i ∧ i≠36)) → (i<extent t u ∨ extent t u+64*u.n≤i) → y.index i=x.index i
  mem : ∀ i,3≤i → i<x.index 2 → y.field i=x.field i
  val : y.value=x.value
  res : y.result=x.result

theorem Cleared.reg (b:Cleared t u s rr x y) (l:30≤i) (hi:i≤35) : y.index i=x.index i := by
  have := PortRoster.bounds t u
  exact b.keep _ (by omega) (by omega)

theorem Cleared.safe (b:Cleared t u s rr x y) (e:extent t u+64*u.n≤i) :
    y.index i=x.index i := by
  have :=PortRoster.bounds t u
  exact b.keep _ (by omega) (Or.inr e)

theorem Cleared.arena (b:Cleared t u s rr x y) (v:Arena t u R x) : Arena t u R y := by
  have :=PortRoster.bounds t u
  have enough:extent t u+64*u.n≤top t u:=by unfold top PortFreshBank.base physical;omega
  refine ⟨v.above,?_,(b.safe enough).trans v.first,(b.safe (by omega)).trans v.last⟩
  rw [b.keep _ (by omega) (by omega)]
  exact v.safe

theorem clearRun (sc:Scalars P) (live:Live t u s x) (lay:PortRoster.Layout t u x)
    (en:Encoded t u rr x) (row:x.index 22=d) (col:x.index 23=r)
    (ptr:x.index 32=p) (exit:x.index 33=g) (hd:d<physical u.n) (hr:r<physical u.n)
    (lp:p<physical u.n) (lg:g<physical u.n) (pd:p≠d) (pr:p≠r) :
    ∃y,Runs sc u (clearRead t) x y (clearFee t u.n) ∧ Cleared t u s (retireRoster rr d r) x y ∧
      y.index 36=(if eval s (target rr p g).1 (target rr p g).2=0 then 0 else 1) := by
  obtain ⟨m,first,f,enc⟩:=eraseBothRun sc lay en row col hd hr
  have b:Live t u s m := f.frame.buffer lay live
  have v:=f.frame.layout lay
  obtain ⟨z,run,step,bit⟩:=inspectRun sc b v enc ((f.reg (by decide:22≤32) (by decide)).trans ptr)
    ((f.reg (by decide:22≤33) (by decide)).trans exit) lp lg
  have bd:=PortRoster.bounds t u
  have side:target (retireRoster rr d r) p g=target rr p g := by
    simp only [target,retireRoster,PortRoster.edit,ite_eq_right pd,ite_eq_right pr]
  rw [side] at bit
  have ar: header t+1<archive t u.n:=by unfold archive;omega
  refine ⟨z,first.seq run,⟨(step.returned b).buffer,?_,?_,?_,?_,
    step.value.trans f.value,step.result.trans f.result⟩,bit⟩
  · exact ⟨(step.keep _ (by omega)).trans v.dim,(step.keep _ (by omega)).trans v.pairs,v.small,
      by rw [step.keep _ (by omega)];exact v.room⟩
  · intro i hi
    exact (step.keep _ (by omega)).trans (enc _ hi)
  · intro i h e
    exact (step.keep i h).trans (f.kept i (by omega) e)
  intro i lo hi
  rw [← f.kept 2 (by omega) (by omega)] at hi
  rw [step.mem _ lo hi,f.field]

theorem Trail.clear (a:Station sc u X w) (mk:k∈w.cs) (pay:w.falling X.desk X.mark k=true)
    (cab:Cabinet X w) (tr:Trail u.n s (w.link k).1 (w.link k).2 (w.stalk k) s₁ j)
    (old:Realized X s) (roster:Shows (physical u.n) rr false X.desk.shelf.rows X.desk.shelf.cols)
    (bd:∀i∈X.desk.shelf.axes,i<physical u.n)
    (live:Live t u s₁ x) (lay:PortRoster.Layout t u x) (en:Encoded t u rr x)
    (row:x.index 22=(w.link k).1) (col:x.index 23=(w.link k).2)
    (ptr:x.index 32=parent X w k) (exit:x.index 33=gate X w k) (δ:Lex P) :
    ∃y,Runs sc u (clearRead t) x y (clearFee t u.n) ∧
      Cleared t u s₁ (retireRoster rr (w.link k).1 (w.link k).2) x y ∧
      (y.index 36≠0 ↔ Touch (retired (a.shiftBoard δ) k mk).M (parent X w k) (gate X w k)) := by
  obtain ⟨touch,rp,rg⟩:=survived a mk pay cab
  obtain ⟨lp,lg⟩:=Shelf.places a.armed.ready.live.sparse touch
  have wh:=RebuildRetire.panel (s:=a.board) mk
  obtain ⟨ld,rest⟩:=List.nodup_cons.mp (wh.nodup_iff.mp a.board.w.labels)
  have lc:=(List.nodup_cons.mp rest).1
  have pd: parent X w k≠(w.link k).1:=fun e=>ld (List.mem_cons_of_mem _
    (show (w.link k).1∈shorter a.board.w k from e ▸ rp))
  have pr: parent X w k≠(w.link k).2:=fun e=>lc (show (w.link k).2∈shorter a.board.w k from e ▸ rp)
  obtain ⟨hd,hr⟩:=links a mk
  obtain ⟨y,run,met,bit⟩:=clearRun sc live lay en row col ptr exit
    (bd _ (List.mem_append.mpr (.inl hd))) (bd _ (List.mem_append.mpr (.inr hr)))
    (bd _ lp) (bd _ lg) pd pr
  exact ⟨y,run,met,tr.sensed a mk old roster (bd _ lp) touch rp rg bit⟩

#print axioms Cleared.reg
#print axioms Cleared.safe
#print axioms Cleared.arena
#print axioms clearRun
#print axioms Trail.clear
end PortEpoch.Physical.Schur
