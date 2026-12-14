import PortChartGaugeFaceRead

/-! Four metadata writes compile a raw cut into an addressed card without changing its pivot, orientation, or bit-mask pointer. -/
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

def faceSend := write 31 3 ;;ₚ write 33 1 ;;ₚ write 34 1 ;;ₚ write 22 1
def face := faceRead ;;ₚ faceSide ;;ₚ faceSend

theorem faceSent (sc : Scalars P) (u : Input F P) (pos : x.index 27=J+1) (lo : 49≤J) :
    ∃ y,Runs sc u faceSend x y 10 ∧ Patch x y J (J+7) ∧
      y.index 27=J+7 ∧ y.index (J+1)=x.index 31 ∧ y.index (J+4)=x.index 33 ∧
      y.index (J+5)=x.index 34 ∧ y.index (J+6)=x.index 22 ∧
      y.index J=x.index J ∧ y.index (J+2)=x.index (J+2) ∧ y.index (J+3)=x.index (J+3) := by
  obtain ⟨v0,p0,w0,c0,r0,k0⟩ := writeRun sc u 31 3 pos (by omega)
  obtain ⟨v1,p1,w1,c1,r1,k1⟩ := writeRun sc u 33 1 c0 (by omega)
  obtain ⟨v2,p2,w2,c2,r2,k2⟩ := writeRun sc u 34 1 c1 (by omega)
  obtain ⟨v3,p3,w3,c3,r3,k3⟩ := writeRun sc u 22 1 c2 (by omega)
  have whole := w0.append (w1.append (w2.append w3 (by omega) (by omega)) (by omega) (by omega)) (by omega) (by omega)
  refine ⟨v3,p0.seq (p1.seq (p2.seq p3)),whole.widen (by omega) (by omega),c3,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [k3 (J+1) (by omega) (by omega),k2 (J+1) (by omega) (by omega),k1 (J+1) (by omega) (by omega),r0]
  · rw [k3 (J+4) (by omega) (by omega),k2 (J+4) (by omega) (by omega),r1,k0 33 (by omega) (by omega)]
  · rw [k3 (J+5) (by omega) (by omega),r2,k1 34 (by omega) (by omega),k0 34 (by omega) (by omega)]
  · rw [r3,k2 22 (by omega) (by omega),k1 22 (by omega) (by omega),k0 22 (by omega) (by omega)]
  · rw [k3 J (by omega) (by omega),k2 J (by omega) (by omega),k1 J (by omega) (by omega),k0 J (by omega) (by omega)]
  · rw [k3 (J+2) (by omega) (by omega),k2 (J+2) (by omega) (by omega),k1 (J+2) (by omega) (by omega),k0 (J+2) (by omega) (by omega)]
  rw [k3 (J+3) (by omega) (by omega),k2 (J+3) (by omega) (by omega),k1 (J+3) (by omega) (by omega),k0 (J+3) (by omega) (by omega)]

theorem faceRun (sc : Scalars P) (u : Input F P) (pos : x.index 27=J) (lo : 49≤J)
    (zero : x.index 20=0) (tx : x.index 23=T) (cx : x.index 24=C) (lx : x.index 25=L)
    (tip : x.index J=i) (price : x.index 16=S) (mask : x.index 22=M)
    (side : x.index (J+2)=rev.toNat) :
    ∃ y,Runs sc u face x y (7*i+23) ∧ Patch x y J (J+7) ∧
      y.index 27=J+7 ∧ y.index (J+1)=upper S i ∧ y.index (J+4)=sideBegin rev T C ∧
      y.index (J+5)=sideEnd rev C L ∧ y.index (J+6)=M ∧
      y.index J=i ∧ y.index (J+2)=rev.toNat ∧ y.index (J+3)=x.index (J+3) := by
  obtain ⟨z,p,f,a,b,c⟩ := faceReadRun sc u pos lo tip price side
  have d (j : Nat) (m : j≤26) (n : j≠11) := (f.free J J).low lo m n
  obtain ⟨v,q,g,e,r,k,l⟩ := sideRun sc u c ((d _ (by decide) (by decide)).trans zero)
    ((d _ (by decide) (by decide)).trans tx) ((d _ (by decide) (by decide)).trans cx)
    ((d _ (by decide) (by decide)).trans lx)
  obtain ⟨y,t,h,o,s,i1,i2,i3,i4,i5,i6⟩ := faceSent sc u (e.trans a) lo
  have j := (f.trans g).free J (J+7)
  have qx (i : Nat) (l : 49≤i) := (f.trans g).high l (.inr (Nat.zero_le i))
  exact ⟨y,p.seq (q.seq t),j.trans h,o,s.trans (r.trans b),i1.trans k,i2.trans l,
    i3.trans ((j.low lo (by decide) (by decide)).trans mask),i4.trans ((qx _ lo).trans tip),
    i5.trans ((qx _ (by omega)).trans side),i6.trans (qx _ (by omega))⟩

#print axioms faceRun
end Form
end PortGauge

