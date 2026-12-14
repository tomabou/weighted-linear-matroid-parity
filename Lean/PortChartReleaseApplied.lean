import PortChartReleaseMachine
import PortChartSweepPlays
import PortClipVacant

/-! Extensional meaning of the actual three charged edits; the sparse
donor may be detached on both banks without changing the dense answer.
Only the remaining axes represent the Schur complement. -/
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

open PortChart.Exit (owns)
open PortChart.Exit.Sweeper (Match Realized)
open PortOwnership (Rules Owned)
open ForestLine.Executable (Desk Frontline)
open FiveStoreBudget (tick tick_spec)
open ParityBud (schur)

variable {n : Nat} {src dst : Rules} {X Y : Frontline F P}

theorem Trail.change (p : Trail n s d r c s₁ j) (o:Owned s src)
    (remains : ∀ i a,src i a → a≠c → dst i a) :
    Owned s₁ dst ∧ eval s₁=FiveGraft.pivot (eval s) d r ∧
      j*width n+FiveStore.width s₁≤FiveStore.width s+3 := by
  obtain ⟨mid,two,l,m,h,op,u,v,eq⟩:=p.trace
  obtain ⟨own,right,e⟩:=(o.rank op).twice remains u v
  have f : l*width n+FiveStore.width mid≤FiveStore.width s+1+0*width n:=(tick_spec op).2.1
  refine ⟨own,right.trans ((tick_spec op).1.trans (FivePivot.exact_dense p.hit)),?_⟩
  rw [eq,Nat.add_assoc l m h,Nat.add_mul l]
  omega

theorem Trail.shift (p : Trail n s d r c s₁ j) :
    eval s₁=FiveGraft.pivot (eval s) d r := by
  obtain ⟨mid,two,l,m,h,op,u,v,_⟩:=p.trace
  exact (tick_spec v).1.trans ((tick_spec u).1.trans
    ((tick_spec op).1.trans (FivePivot.exact_dense p.hit)))

theorem Trail.zero (p : Trail n s d r c s₁ j) {L:List Nat} (h:PortClipVacant.Zero (eval s) L) :
    PortClipVacant.Zero (eval s₁) L := by rw [p.shift];exact h.pivot p.hit

theorem Trail.agrees (p : Trail n s d r c s₁ j)
    (old : Match X.desk s)
    (hd:d∈X.desk.shelf.rows) (hr:r∈X.desk.shelf.cols)
    (rows:∀ i∈Y.desk.shelf.rows,i∈X.desk.shelf.rows ∧ i≠d)
    (cols:∀ i∈Y.desk.shelf.cols,i∈X.desk.shelf.cols ∧ i≠r)
    (post:∀ i∈Y.desk.shelf.rows,∀ v∈Y.desk.shelf.cols,
       Y.desk.shelf.M i v=schur X.desk.shelf.M d r i v) :
    Match Y.desk s₁ := by
  intro i hi v hv
  obtain ⟨ai,di⟩:=rows i hi
  obtain ⟨av,rv⟩:=cols v hv
  rw [post i hi v hv,p.shift,FiveGraft.pivot,ite_eq_right di,ite_eq_right rv]
  simp only [schur,old i ai v av,old d hd v av,old d hd r hr,old i ai r hr]

theorem Trail.realized (p : Trail n s d r c s₁ j)
    (old : Realized X s)
    (hd:d∈X.desk.shelf.rows) (hr:r∈X.desk.shelf.cols)
    (rows:∀ i∈Y.desk.shelf.rows,i∈X.desk.shelf.rows ∧ i≠d)
    (cols:∀ i∈Y.desk.shelf.cols,i∈X.desk.shelf.cols ∧ i≠r)
    (post:∀ i∈Y.desk.shelf.rows,∀ v∈Y.desk.shelf.cols,
       Y.desk.shelf.M i v=schur X.desk.shelf.M d r i v)
    (keep : ∀ i a,owns X.desk X.mark i a → a≠c → owns Y.desk Y.mark i a) :
    Realized Y s₁ :=
  ⟨p.agrees old.1 hd hr rows cols post,(p.change old.2 keep).1⟩

#print axioms Trail.change
#print axioms Trail.shift
#print axioms Trail.zero
#print axioms Trail.agrees
#print axioms Trail.realized
end PortEpoch.Physical.Schur
