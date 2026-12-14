import PortChartReleaseRank
import PortClipUse

/-! The Schur edit is a literal subprogram. An intervening automatic
rebuild may move the high-water pointer but not the allocated arena. -/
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

structure Issued (t : Table) (u : Input F P) (s : Store F) (x y : Ctrl F P) : Prop where
  live : Live t u s y
  frame : Stable t (physical u.n) (directory t u.n) (tape x) (tape y)
  value : y.value=x.value
  result : y.result=x.result

theorem low (t : Table) (u : Input F P) : key (directory t u.n) (physical u.n)<top t u := by
  have hi:=PortFreshBank.before t u
  have gap : key (directory t u.n) (physical u.n)+2=PortChart.archive t u.n:=
    (PortScanArena.below t u).2.2.1
  unfold top
  omega

theorem Issued.arena (h : Issued t u s x y) (a : Arena t u R x) :
    Arena t u R y ∧
      (∀ i, top t u≤i → i<limit u.n R → y.index i=x.index i) ∧
       ∀ i, RollRoute.reserve t≤i → i<limit u.n R → y.field i=x.field i := by
  have lo:=low t u
  have hi:R≤limit u.n R:=Nat.le_add_right _ _
  have above:=a.above
  have fixed (i : Nat) (b : top t u≤i) (e : i<limit u.n R) :
      y.index i=x.index i := h.frame.free _ (Nat.lt_of_lt_of_le lo b) (Nat.lt_of_lt_of_le e a.safe)
  exact ⟨⟨above,Nat.le_trans a.safe h.frame.base,(fixed _ (by omega) (by omega)).trans a.first,
      (fixed _ (by omega) (by omega)).trans a.last⟩,fixed,
      fun i b e=>h.frame.field i b (Nat.lt_of_lt_of_le e a.safe)⟩

def machine (a:Recipe .rect (2*k) (4*k+1)):=lift (program a)

theorem machineRun (a:Recipe .rect (2*k) (4*k+1)) (sc:Scalars P)
    (b:Live a.tab u s x) (mem:Arena a.tab u R x)
    (row:x.index 22=d) (col:x.index 23=r) (donor:x.index 24=c)
    (hd:d<physical u.n) (hr:r<physical u.n) (hc:c<physical u.n)
    (nz:eval s d r≠0) :
    ∃ y s₁ j,Runs sc u (machine a) x y (charge a u.n j) ∧ Trail u.n s d r c s₁ j ∧
      Issued a.tab u s₁ x y := by
  have lo:=low a.tab u
  have room : R≤limit u.n R:=Nat.le_add_right _ _
  have hi:=mem.above
  have safe:=mem.safe
  have space:key (directory a.tab u.n) (physical u.n)<x.index (header a.tab+1):=by omega
  obtain ⟨v,s',m,cost,edits,fresh,keep⟩:=execute a b space row col donor hd hr hc nz
  exact ⟨_,s',m,liftRun sc u (x:=x) cost,edits,fresh,keep,rfl,rfl⟩

#print axioms low
#print axioms Issued.arena
#print axioms machineRun
end PortEpoch.Physical.Schur
