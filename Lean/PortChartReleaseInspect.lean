import PortChartReleaseOrient

/-! Test the actual surviving arm after withdrawal. One oriented probe,
then one branch on its exact field value; no historical contact bit. -/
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

open PortRoster (Roster Layout Encoded Slot Shows)
open PortChart.Replay (Untouched)
open StencilPivotBuild (probe firstFee)
open PortGauge.Seek (Window Fixed)
variable {sc:Scalars P} {rr:Roster} {p g:Nat}

def decideGate := fork (.zero (.reg 1)) (block [.lit 36 0]) (block [.lit 36 1])

def inspect (t:Table) := (orient t ;;ₚ lift (probe t)) ;;ₚ decideGate

def inspectFee (t:Table) (n:Nat) := 49*physical n+41+firstFee t (width n)+3

structure Readback (x y : Ctrl F P) : Prop where
  keep : ∀ i,i<7 ∨ i=9 ∨ (24≤i ∧ i≠36) → y.index i=x.index i
  mem : ∀ i,3≤i → i<x.index 2 → y.field i=x.field i
  value : y.value=x.value
  result : y.result=x.result

theorem Readback.returned (v:Readback x y) (b:Live t u s x) : PortClip.Returned t u s x y := by
  let m : RollCode.Tape F := {(tape x) with mem:=y.field}
  have e : StencilShearScalar.Preserve (tape x) m := ⟨fun _ _=>rfl,v.mem⟩
  have a := e.live b
  have f := e.frame b
  have high := StencilPivotWindow.ceiling t
  have reg := StencilPivotWindow.bounds b
  change header t+8≤directory t u.n+physical u.n*9 ∧
    directory t u.n+physical u.n*9≤x.index (header t+1) at reg
  refine ⟨StencilPivotWindow.keep a ?_ (fun _ _=>rfl),?_,v.value,v.result⟩
  · intro i h
    change i<7 ∨ i=9 ∨ header t≤i ∧ i<directory t u.n+physical u.n*9 ∨
      x.index (header t+1)≤i at h
    exact v.keep _ (by omega)
  refine ⟨Nat.le_of_eq (v.keep _ (by decide)).symm,f.keep,
    ⟨v.keep _ (by omega),v.keep _ (by omega)⟩,
    fun i lo _=>v.keep i (by omega),Nat.le_of_eq (v.keep _ (by omega)).symm⟩

theorem decideRun (sc:Scalars P) (u:Input F P) (x:Ctrl F P) :
    Runs sc u decideGate x (setI x 36 (if x.field 1=0 then 0 else 1)) 3 := by
  by_cases h : x.field 1=0
  · rw [ite_eq_left h]
    exact (Runs.yes (d:=.zero (.reg 1)) h (straight sc u x [.lit 36 0]) _).mono (by decide)
  rw [ite_eq_right h]
  exact (Runs.no (d:=.zero (.reg 1)) h (straight sc u x [.lit 36 1]) _).mono (by decide)

def target (rr:Roster) (p g:Nat) :=
  let b:=Slot.rows false (rr p)
  (left b p g,right b p g)

theorem inspectRun (sc:Scalars P) (b:Live t u s x) (lay:Layout t u x) (v:Encoded t u rr x)
    (ptr:x.index 32=p) (gate:x.index 33=g) (lo:p<physical u.n) (hi:g<physical u.n) :
    ∃ y,Runs sc u (inspect t) x y (inspectFee t u.n) ∧ Readback x y ∧
      y.index 36=(if eval s (target rr p g).1 (target rr p g).2=0 then 0 else 1) := by
  obtain ⟨z,run0,keep,l,r⟩:=orientRun sc lay v ptr gate lo
  have old:=PortClip.safe (show Untouched x z 10 29 from
    ⟨fun i h=>keep.same i (by omega),keep.field,keep.val,keep.res⟩) lay b
  have lz : (tape z).ix 22=(target rr p g).1:=l
  have rz : (tape z).ix 23=(target rr p g).2:=r
  have hd : (tape z).ix 22<physical u.n:=by rw [lz];change left (Slot.rows false (rr p)) p g<_ ;unfold left;split <;>assumption
  have hr : (tape z).ix 23<physical u.n:=by rw [rz];change right (Slot.rows false (rr p)) p g<_ ;unfold right;split <;>assumption
  obtain ⟨m,run,h,eq⟩:=StencilPivotBuild.lookup old.buffer (PortDispatch.capacity u.n) hd hr
  rw [lz,rz] at eq
  let a:=pack z m z.pc
  refine ⟨_,(run0.seq (liftRun sc u (x:=z) run)).seq (decideRun sc u a),
    ⟨?_,?_,keep.val,keep.res⟩,?_⟩
  · intro i bound
    rw [set_ne _ _ (by omega)]
    exact (show a.index i=z.index i from h.fixed _ (by unfold StencilShearScalar.Saved;omega)).trans
      (keep.same _ (by omega))
  · intro i b₁ b₂
    exact (h.mem i b₁ (by change i<z.index 2;rw [keep.same 2 (by decide)];exact b₂)).trans
      (congrFun keep.field i)
  change (if m.mem 1=0 then 0 else 1)=_
  rw [eq]

#print axioms Readback.returned
#print axioms decideRun
#print axioms inspectRun
end PortEpoch.Physical.Schur
