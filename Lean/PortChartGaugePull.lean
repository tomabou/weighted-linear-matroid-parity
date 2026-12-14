import PortChartGaugeSteer

/-! Read a seven-word card; step K to the following card before in-place mask formation. Both source and destination use caller-chosen physical addresses. -/
namespace PortGauge
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun)
open PortPivot (Bid)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live Returned)

open StencilGaugeLane (flags)
open StencilClipLane (Bits)
open StencilPivotBuild (probe firstFee)
open PortChart.PriceBank (At ptrs read)
open StencilPivotWindow (ceiling bounds)
open StencilShearScalar (Preserve Saved)
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
namespace Deck
variable {F P : Type} {u : Input F P} {t : Table} {d r : Nat} {x y z : Ctrl F P}
    {i j k n p : Nat} {ys : List Nat} {H : Nat→Bool} {rev : Bool} {s s₂ : Store F}
    {l : Nat} {a : Recipe .rect (2*l) (4*l+1)}

open PortChart.Replay (Untouched hop jumped hopRun)
open Seek (Query Ready Bank Cells)
variable {K A B J M N R E W : Nat} {q : Query P}

structure Focus (x : Ctrl F P) (J : Nat) : Prop where
  tip : x.index 24=x.index J
  main : x.index 25=x.index (J+1)
  aux : x.index 26=x.index (J+1)+1
  mode : x.index 28=x.index (J+2)
  zero : x.index 29=0
  src : x.index 37=x.index (J+3)
  start : x.index 30=x.index (J+4)
  stop : x.index 36=x.index (J+5)
  mask : x.index 27=x.index (J+6)
  left : x.index 38=x.index (J+6)
  count : x.index 39=0


def pull (d : Nat) := block [.get d 41,.inc 41]
def fill := block [.mov 26 25,.inc 26,.lit 29 0,.mov 38 27,.lit 39 0]

structure Loaded (x : Ctrl F P) (J : Nat) : Prop where
  tip : x.index 24=x.index J
  main : x.index 25=x.index (J+1)
  mode : x.index 28=x.index (J+2)
  src : x.index 37=x.index (J+3)
  start : x.index 30=x.index (J+4)
  stop : x.index 36=x.index (J+5)
  mask : x.index 27=x.index (J+6)

theorem linked (a : Untouched x y 11 44) (b : Untouched y z 11 44) : Untouched x z 11 44 :=
  ⟨fun _ h=>(b.same _ h).trans (a.same _ h),b.field.trans a.field,b.val.trans a.val,b.res.trans a.res⟩
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P}

theorem pullRun (sc : Scalars P) (u : Input F P) (d : Nat) (ok : 11≤d ∧ d≤40)
    (loc : x.index 41=J) :
    ∃ y,Runs sc u (pull d) x y 2 ∧ Untouched x y 11 44 ∧ y.index 41=J+1 ∧
      y.index d=x.index J ∧ (∀i,i≠d → i≠41 → y.index i=x.index i) := by
  let y := after sc x [.get d 41,.inc 41]
  have keep (i : Nat) (a : i≠d) (b : i≠41) : y.index i=x.index i := by
    simp only [y,after,act,set_ne _ _ a,set_ne _ _ b]
  refine ⟨y,straight sc u x _,⟨fun i h=>keep i (by omega) (by omega),rfl,rfl,rfl⟩,?_,?_,keep⟩
  · simp [y,after,act,setI,put,show 41≠d by omega,loc]
  simp [y,after,act,setI,put,show d≠41 by omega,loc]

theorem fillRun (sc : Scalars P) (u : Input F P) (f : Loaded x J) (lo : 49≤J) :
    ∃ y,Runs sc u fill x y 5 ∧ Untouched x y 11 44 ∧ y.index 40=x.index 40 ∧
      y.index 41=x.index 41 ∧ Focus y J := by
  let y := after sc x [.mov 26 25,.inc 26,.lit 29 0,.mov 38 27,.lit 39 0]
  have safe : Untouched x y 11 44 := by
    refine ⟨?_,rfl,rfl,rfl⟩
    intro i e
    simp only [y,after,act]
    repeat rw [set_ne _ _ (by omega)]
  refine ⟨y,straight sc u x _,safe,rfl,rfl,?_⟩
  have e (n : Nat) : y.index (J+n)=x.index (J+n) := safe.same _ (by omega)
  exact ⟨f.tip.trans (e 0).symm,f.main.trans (e 1).symm,
    congrArg (·+1) (f.main.trans (e 1).symm),f.mode.trans (e 2).symm,rfl,
    f.src.trans (e 3).symm,f.start.trans (e 4).symm,f.stop.trans (e 5).symm,
    f.mask.trans (e 6).symm,f.mask.trans (e 6).symm,rfl⟩

#print axioms pullRun
#print axioms fillRun
end Deck
end PortGauge

