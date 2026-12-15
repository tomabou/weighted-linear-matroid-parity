import PortChartGaugeAxisEval

/-! One row or column coordinate becomes a contiguous four-word record in at most 11 times its numeric name plus twenty instructions. -/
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

theorem Patch.free (h : Patch x y 0 0) (L E : Nat) : Patch x y L E :=
  ⟨fun _ m _=>h.ix _ m (.inr (Nat.zero_le _)),h.field,h.val,h.result⟩

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P}

def axisSend := write 29 1 ;;ₚ write 30 1 ;;ₚ write 31 1 ;;ₚ write 32 1
def axis := axisEval ;;ₚ axisSend

theorem axisSent (sc : Scalars P) (u : Input F P) (pos : x.index 27=T) (lo : 49≤T) :
    ∃ y,Runs sc u axisSend x y 8 ∧ Patch x y T (T+4) ∧
      y.index 27=T+4 ∧ y.index 28=x.index 28 ∧
      y.index T=x.index 29 ∧ y.index (T+1)=x.index 30 ∧
      y.index (T+2)=x.index 31 ∧ y.index (T+3)=x.index 32 := by
  obtain ⟨v0,p0,w0,c0,r0,k0⟩ := writeRun sc u 29 1 pos lo
  obtain ⟨v1,p1,w1,c1,r1,k1⟩ := writeRun sc u 30 1 c0 (by omega)
  obtain ⟨v2,p2,w2,c2,r2,k2⟩ := writeRun sc u 31 1 c1 (by omega)
  obtain ⟨v3,p3,w3,c3,r3,k3⟩ := writeRun sc u 32 1 c2 (by omega)
  have whole := w0.append (w1.append (w2.append w3 (by omega) (by omega)) (by omega) (by omega)) (by omega) (by omega)
  refine ⟨v3,p0.seq (p1.seq (p2.seq p3)),whole,c3,?_,?_,?_,?_,?_⟩
  · rw [k3 28 (by omega) (by omega),k2 28 (by omega) (by omega),k1 28 (by omega) (by omega),k0 28 (by omega) (by omega)]
  · rw [k3 T (by omega) (by omega),k2 T (by omega) (by omega),k1 T (by omega) (by omega),r0]
  · rw [k3 (T+1) (by omega) (by omega),k2 (T+1) (by omega) (by omega),r1,k0 30 (by omega) (by omega)]
  · rw [k3 (T+2) (by omega) (by omega),r2,k1 31 (by omega) (by omega),k0 31 (by omega) (by omega)]
  rw [r3,k2 32 (by omega) (by omega),k1 32 (by omega) (by omega),k0 32 (by omega) (by omega)]

theorem axisRun (sc : Scalars P) (u : Input F P) (pos : x.index 27=T) (lo : 49≤T)
    (src : x.index 28=X) (tag : x.index X=i) (m : x.index 22=M) (price : x.index 16=S) :
    ∃ y,Runs sc u axis x y (11*i+20) ∧ Patch x y T (T+4) ∧
      y.index 27=T+4 ∧ y.index 28=X+1 ∧
      y.index T=i ∧ y.index (T+1)=M+i ∧
      y.index (T+2)=lower S i ∧ y.index (T+3)=lower S i+1 := by
  obtain ⟨z,p,f,a,b,c,d,e,h⟩ := evaluated sc u (by rw [src,tag] : x.index (x.index 28)=i)
  obtain ⟨y,q,g,cur,v,l,r,j,k⟩ := axisSent sc u (a.trans pos) lo
  exact ⟨y,p.seq q,(f.free _ _).trans g,cur,by rw [v,b,src],l.trans c,by rw [r,d,m],
    by rw [j,e,price],by rw [k,h,price]⟩

#print axioms axisRun
end Form
end PortGauge

