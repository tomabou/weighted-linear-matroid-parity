import PortChartGaugeSeek
import PortChartHop

/-! One linear copy of a stored cut mask into the common rank-update workspace. Transposition is handled in the same loop by an xor computed with ordinary index comparisons. -/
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

structure Patch (M N : Nat) (x y : Ctrl F P) : Prop where
  keep : ∀j,(j<37 ∨ 44<j) → (j<M ∨ M+N≤j) → y.index j=x.index j
  mem : y.field=x.field
  value : y.value=x.value
  result : y.result=x.result

theorem Patch.refl (x : Ctrl F P) : Patch M N x x :=
  ⟨fun _ _ _=>rfl,rfl,rfl,rfl⟩

theorem Patch.trans (a : Patch M N x y) (b : Patch M N y z) : Patch M N x z :=
  ⟨fun _ h g=>(b.keep _ h g).trans (a.keep _ h g),b.mem.trans a.mem,b.value.trans a.value,
    b.result.trans a.result⟩

structure Copy (M N R : Nat) (H : Nat→Bool) (rev : Bool) (x y : Ctrl F P) (i : Nat) : Prop where
  patch : Patch M N x y
  src : y.index 37=R+i
  dst : y.index 38=M+i
  count : y.index 39=i
  data : ∀j<i,y.index (M+j)=(flags H rev j).toNat

structure Source (M N R : Nat) (H : Nat→Bool) (rev : Bool) (x : Ctrl F P) : Prop where
  safe : 49≤M
  apart : M+N≤R
  dim : x.index 1=N
  mode : x.index 28=rev.toNat
  first : x.index 37=R
  left : x.index 38=M
  zero : x.index 39=0
  data : ∀j<N,x.index (R+j)=(H j).toNat

def fetch := block [.get 43 37]
def bit (a : Nat) := block [.lit 44 a]
def xor := equal 43 28 (bit 0) (bit 1)
def output := block [.save 38 44,.inc 37,.inc 38,.inc 39]
def stamp := (fetch ;;ₚ xor) ;;ₚ output
def copy := loop (.le 1 39) stamp

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P}

theorem pickBit (sc : Scalars P) (u : Input F P) (x : Ctrl F P) (a b : Bool)
    (input : x.index (x.index 37)=a.toNat) (mode : x.index 28=b.toNat) :
    let v := setI x 43 a.toNat
    let y := setI v 44 (if b then (!a).toNat else a.toNat)
    Runs sc u (fetch ;;ₚ xor) x y 5 := by
  let v := setI x 43 a.toNat
  have p : Runs sc u fetch x v 1 := by
    rw [show v=setI x 43 (x.index (x.index 37)) by rw [input]]
    exact straight sc u x [.get 43 37]
  have q : v.index 28=b.toNat := (set_ne _ _ (by decide)).trans mode
  have r : v.index 43=a.toNat := set_eq _ _ _
  cases a <;> cases b
  · exact (p.seq (Runs.eq (i:=43) (j:=28) (r.trans q.symm) (straight sc u v [.lit 44 0]) (bit 1))).mono (by decide)
  · exact p.seq (Runs.ne (i:=43) (j:=28) (by rw [r,q];decide) (straight sc u v [.lit 44 1]) (bit 0))
  · exact p.seq (Runs.ne (i:=43) (j:=28) (by rw [r,q];decide) (straight sc u v [.lit 44 1]) (bit 0))
  exact (p.seq (Runs.eq (i:=43) (j:=28) (r.trans q.symm) (straight sc u v [.lit 44 0]) (bit 1))).mono (by decide)

#print axioms pickBit
end Deck
end PortGauge

