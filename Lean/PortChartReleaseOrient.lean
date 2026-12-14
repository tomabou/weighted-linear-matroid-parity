import PortChartReleaseMachine
import PortChartGaugeProbe

/-! Read the row class of the incoming sender, then orient the
post-Schur gate probe from the loaded Door registers. -/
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

def prepare (t:Table) :=
  PortRoster.prep t ;;ₚ block [.mov 13 32] ;;ₚ PortRoster.prepare

def point (b:Bool) := if b then block [.mov 22 32,.mov 23 33]
  else block [.mov 22 33,.mov 23 32]

def orient (t:Table) :=
  prepare t ;;ₚ PortRoster.choose (fun m=>point (Slot.rows false m))

def left (b:Bool) (p g:Nat) := if b then p else g
def right (b:Bool) (p g:Nat) := if b then g else p

theorem prepareRun (sc : Scalars P) (lay : Layout t u x) (v : Encoded t u rr x)
    (ptr:x.index 32=p) (lo:p<physical u.n) :
    ∃ y, Runs sc u (prepare t) x y (49*physical u.n+31) ∧ Untouched x y 10 21 ∧
      PortRoster.Keys y ∧ y.index 19=(rr p).code := by
  obtain ⟨w,b,f,a⟩ := PortRoster.prepRun sc lay
  let z := setI w 13 (w.index 32)
  have mov : Runs sc u (block [.mov 13 32]) w z 1 := straight sc u w _
  have keep : Untouched x z 10 21 :=
    ⟨fun k l=>(set_ne w _ (by omega)).trans (f.same k l),f.field,f.val,f.res⟩
  have ks : PortRoster.Keys z := ⟨a.zero,a.one,a.two,a.three⟩
  have got : z.index 13=p := (f.same 32 (by decide)).trans ptr
  obtain ⟨l,d,h,keys,_,e⟩ := PortRoster.prepareRun sc (v.scratch keep) ks a.memory got lo
  have keep' : Untouched x l 10 21 :=
    ⟨fun i w=>(h.same _ (by omega) (by omega) (by omega)).trans (keep.same i w),
      h.field.trans keep.field,h.val.trans keep.val,h.res.trans keep.res⟩
  exact ⟨l,(b.seq (mov.seq d)).mono (by unfold physical at *;omega),keep',keys,e⟩

theorem pointRun (sc:Scalars P) (u:Input F P) (b:Bool)
    (ptr:x.index 32=p) (gate:x.index 33=g) :
    ∃y,Runs sc u (point b) x y 2 ∧ Untouched x y 22 23 ∧
      y.index 22=left b p g ∧ y.index 23=right b p g := by
  cases b
  · refine ⟨_,straight sc u x [.mov 22 33,.mov 23 32],⟨?_,rfl,rfl,rfl⟩,gate,ptr⟩
    intro i h
    simp only [after,act];repeat rw [set_ne _ _ (by omega)]
  refine ⟨_,straight sc u x [.mov 22 32,.mov 23 33],⟨?_,rfl,rfl,rfl⟩,ptr,gate⟩
  intro i h
  simp only [after,act];repeat rw [set_ne _ _ (by omega)]

theorem orientRun (sc : Scalars P) (lay : Layout t u x) (v : Encoded t u rr x)
    (ptr:x.index 32=p) (gate:x.index 33=g) (lo:p<physical u.n) :
    let b:=Slot.rows false (rr p)
    ∃ y, Runs sc u (orient t) x y (49*physical u.n+41) ∧ Untouched x y 10 23 ∧
      y.index 22=left b p g ∧ y.index 23=right b p g := by
  obtain ⟨z,start,h,key0,tag⟩:=prepareRun sc lay v ptr lo
  obtain ⟨y,q,keep,L,R⟩:=pointRun sc u (Slot.rows false (rr p))
    ((h.same 32 (by decide)).trans ptr) ((h.same 33 (by decide)).trans gate)
  rw [←Slot.decode (rr p),←tag] at q
  have chosen:=PortRoster.chooseRun (f:=fun m=>point (Slot.rows false m)) key0 q
  exact ⟨y,start.seq chosen,⟨fun i m=>(keep.same _ (by omega)).trans (h.same _ (by omega)),
    keep.field.trans h.field,keep.val.trans h.val,keep.res.trans h.res⟩,L,R⟩

#print axioms prepareRun
#print axioms pointRun
#print axioms orientRun
end PortEpoch.Physical.Schur
