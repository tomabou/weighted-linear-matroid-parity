import PortChartGaugePut

/-! Converting a raw physical label to the mask and score addresses used in every later cut scan. -/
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
namespace Form
variable {F P : Type} {u : Input F P} {t : Table} {d r : Nat} {x y z : Ctrl F P}
    {i j k n p : Nat} {ys : List Nat} {H : Nat→Bool} {rev : Bool} {s s₂ : Store F}
    {l : Nat} {a : Recipe .rect (2*l) (4*l+1)}

open PortChart.Replay (Untouched hop jumped hopRun)
open Seek (Query Ready Bank Cells)
variable {K A B J M N R E W : Nat} {q : Query P}

open Deck (Addresses Geometry)
open Cache (upper lower)
variable {S D L V U X T C : Nat} {rs cs xs : List Nat}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P}

def axisGet := block [.get 29 28,.inc 28,.mov 30 22,.mov 31 16,.inc 31,.inc 31]
def axisEval := axisGet ;;ₚ hop 30 29 1 ;;ₚ hop 31 29 4 ;;ₚ block [.mov 32 31,.inc 32]

theorem axisRead (sc : Scalars P) (u : Input F P) (x : Ctrl F P) :
    ∃ y,Runs sc u axisGet x y 6 ∧ Patch x y 0 0 ∧
      y.index 27=x.index 27 ∧ y.index 28=x.index 28+1 ∧
      y.index 29=x.index (x.index 28) ∧ y.index 30=x.index 22 ∧ y.index 31=x.index 16+2 := by
  let y := after sc x [.get 29 28,.inc 28,.mov 30 22,.mov 31 16,.inc 31,.inc 31]
  refine ⟨y,straight sc u x _,⟨?_,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩
  intro i h _
  unfold fixed at h
  simp only [y,after,act,setI,put,ite_eq_right (show i≠31 by omega),ite_eq_right (show i≠30 by omega),
    ite_eq_right (show i≠29 by omega),ite_eq_right (show i≠28 by omega)]

theorem evaluated (sc : Scalars P) (u : Input F P) (tag : x.index (x.index 28)=i) :
    ∃ y, Runs sc u axisEval x y (11*i+12) ∧ Patch x y 0 0 ∧
      y.index 27=x.index 27 ∧ y.index 28=x.index 28+1 ∧
      y.index 29=i ∧ y.index 30=x.index 22+i ∧ y.index 31=lower (x.index 16) i ∧
      y.index 32=lower (x.index 16) i+1 := by
  obtain ⟨m,p,h,c,b,w,r,j⟩ := axisRead sc u x
  obtain ⟨n,q,t,d,a⟩ := hopped sc u m 30 29 1 (by decide) (by decide) (by decide) 0 0
  obtain ⟨o,f,l,e,g⟩ := hopped sc u n 31 29 4 (by decide) (by decide) (by decide) 0 0
  let y := setI (setI o 32 (o.index 31)) 32 (o.index 31+1)
  have endR : Runs sc u (block [.mov 32 31,.inc 32]) o y 2 := by
    exact straight sc u o [.mov 32 31,.inc 32]
  have keep (i : Nat) (h : i≠32) : y.index i=o.index i := by
    unfold y;rw [set_ne _ _ h,set_ne _ _ h]
  have patch : Patch o y 0 0 := ⟨fun _ a _=>keep _ (by unfold fixed at a;omega),rfl,rfl,rfl⟩
  have y29 : n.index 29=i := (a _ (by decide) (by decide)).trans (w.trans tag)
  have y31 : o.index 31=lower (x.index 16) i := by
    rw [e,a 31 (by decide) (by decide),j,y29,lower];omega
  refine ⟨y,(p.seq (q.seq (f.seq endR))).mono ?_,h.trans (t.trans (l.trans patch)),?_,?_,?_,?_,?_,?_⟩
  · rw [y29,w,tag];omega
  · rw [keep _ (by decide),g 27 (by decide) (by decide),a 27 (by decide) (by decide),c]
  · rw [keep _ (by decide),g 28 (by decide) (by decide),a 28 (by decide) (by decide),b]
  · rw [keep _ (by decide),g 29 (by decide) (by decide),y29]
  · rw [keep _ (by decide),g 30 (by decide) (by decide),d,r,w,tag,Nat.mul_one]
  · rw [keep _ (by decide),y31]
  unfold y; rw [set_eq,y31]

#print axioms evaluated
end Form
end PortGauge

