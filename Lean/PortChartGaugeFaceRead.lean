import PortChartGaugeAxisLoop

/-! Loading the actual tip and orientation. The upper score pointer is computed by a bounded unary walk on the physical label. -/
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

def faceGet := block [.get 29 27,.mov 31 16,.inc 27,.mov 32 27,.inc 32,.get 32 32]
def faceRead := faceGet ;;ₚ hop 31 29 4

theorem faceBegin (sc : Scalars P) (u : Input F P) (pos : x.index 27=J) (lo : 49≤J) :
    ∃ y,Runs sc u faceGet x y 6 ∧ Patch x y 0 0 ∧
      y.index 27=J+1 ∧ y.index 29=x.index J ∧ y.index 31=x.index 16 ∧
      y.index 32=x.index (J+2) := by
  let y := after sc x [.get 29 27,.mov 31 16,.inc 27,.mov 32 27,.inc 32,.get 32 32]
  refine ⟨y,straight sc u x _,⟨?_,rfl,rfl,rfl⟩,?_,?_,rfl,?_⟩
  · intro i h _
    unfold fixed at h
    simp only [y,after,act];repeat rw [set_ne _ _ (by omega)]
  · simpa [y,after,act,setI,put] using pos
  · simp [y,after,act,setI,put,pos]
  simp [y,after,act,setI,put,pos,show J+2≠32 by omega,show J+2≠31 by omega,
    show J+2≠29 by omega,show J+2≠27 by omega]

theorem faceReadRun (sc : Scalars P) (u : Input F P) (pos : x.index 27=J) (lo : 49≤J)
    (tip : x.index J=i) (price : x.index 16=S)
    (side : x.index (J+2)=rev.toNat) :
    ∃ y,Runs sc u faceRead x y (7*i+8) ∧ Patch x y 0 0 ∧
      y.index 27=J+1 ∧ y.index 31=upper S i ∧ y.index 32=rev.toNat := by
  obtain ⟨m,p,f,c,b,v,h⟩ := faceBegin sc u pos lo
  obtain ⟨y,q,g,d,a⟩ := hopped sc u m 31 29 4 (by decide) (by decide) (by decide) 0 0
  exact ⟨y,(p.seq q).mono (by rw [b,tip];omega),f.trans g,
    (a _ (by decide) (by decide)).trans c,by rw [d,v,price,b,tip,upper];omega,
    (a _ (by decide) (by decide)).trans (h.trans side)⟩

def sideBegin (rev : Bool) (T C : Nat) := if rev then T else C
def sideEnd (rev : Bool) (C L : Nat) := if rev then C else L
def pickCol := block [.mov 33 24,.mov 34 25]
def pickRow := block [.mov 33 23,.mov 34 24]
def faceSide := equal 32 20 pickCol pickRow

theorem sideRun (sc : Scalars P) (u : Input F P) (s : x.index 32=rev.toNat)
    (zero : x.index 20=0) (tx : x.index 23=T) (cx : x.index 24=C) (lx : x.index 25=L) :
    ∃ y,Runs sc u faceSide x y 5 ∧ Patch x y 0 0 ∧
      y.index 27=x.index 27 ∧ y.index 31=x.index 31 ∧
      y.index 33=sideBegin rev T C ∧ y.index 34=sideEnd rev C L := by
  have f (i j : Nat) : Patch x (setI (setI x 33 i) 34 j) 0 0 := by
    refine ⟨?_,rfl,rfl,rfl⟩; intro k h _;unfold fixed at h
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega)]
  cases rev
  · let y := setI (setI x 33 (x.index 24)) 34 (x.index 25)
    have p : Runs sc u pickCol x y 2 := straight sc u x [.mov 33 24,.mov 34 25]
    exact ⟨y,(Runs.eq (i:=32) (j:=20) (s.trans zero.symm) p pickRow).mono (by decide),
      f _ _,rfl,rfl,cx,lx⟩
  let y := setI (setI x 33 (x.index 23)) 34 (x.index 24)
  have p : Runs sc u pickRow x y 2 := straight sc u x [.mov 33 23,.mov 34 24]
  exact ⟨y,Runs.ne (i:=32) (j:=20) (by rw [s,zero];decide) p pickCol,
    f _ _,rfl,rfl,tx,cx⟩

#print axioms faceReadRun
#print axioms sideRun
end Form
end PortGauge

