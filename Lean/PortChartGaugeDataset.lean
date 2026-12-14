import PortChartGaugeAccumulate

/-! Invariant for a two-score vector sweep. Besides the computed prefix it protects the complete old price bank and the as-yet unread suffix; the induction therefore also covers initial garbage in the cache. -/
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
namespace Cache
variable {F P : Type} {u : Input F P} {t : Table} {d r : Nat} {x y z : Ctrl F P}
    {i j k n p : Nat} {ys : List Nat} {H : Nat→Bool} {rev : Bool} {s s₂ : Store F}
    {l : Nat} {a : Recipe .rect (2*l) (4*l+1)}

open PortChart.Replay (Untouched hop jumped hopRun)
open Seek (Query Ready Bank Cells)
variable {K A B J M N R E W : Nat} {q : Query P}

open Deck (value)
open ParityPrice (Lex)
variable {S D L : Nat} {init on : Bool}

def source (init : Bool) (D i : Nat) := D+i*stride init
def upper (S i : Nat) := S+4*i
def lower (S i : Nat) := S+4*i+2

structure Frame (x y : Ctrl F P) (S N : Nat) : Prop where
  ix : ∀i,fixed i → y.index i=x.index i
  field : y.field=x.field
  result : y.result=x.result
  outside : ∀i,i<S ∨ S+4*N≤i → y.value i=x.value i

theorem Frame.refl (x : Ctrl F P) : Frame x x S N :=
  ⟨fun _ _=>rfl,rfl,rfl,fun _ _=>rfl⟩

theorem Frame.trans (a : Frame x y S N) (b : Frame y z S N) : Frame x z S N :=
  ⟨fun _ l=>(b.ix _ l).trans (a.ix _ l),b.field.trans a.field,b.result.trans a.result,
    fun _ h=>(b.outside _ h).trans (a.outside _ h)⟩

theorem Frame.before (a : Frame x y S N) (h : i+2≤S) : value y i=value x i := by
  rw [value,value,a.outside _ (.inl (by omega)),a.outside _ (.inl (by omega))]

theorem Frame.later (a : Frame x y S N) (h : S+4*N≤i) : value y i=value x i := by
  rw [value,value,a.outside _ (.inr (by omega)),a.outside _ (.inr (by omega))]

variable [IntModule P]
structure Calculated (init : Bool) (H : Nat→Bool) (D S : Nat) (x y : Ctrl F P) (i : Nat) : Prop where
  plus : value y (upper S i) =
    applyTo init (H i) true (value x (source init D i)) (value x (upper S i))
  minus : value y (lower S i) =
    applyTo init (H i) false (value x (source init D i)) (value x (lower S i))

structure Slice (init : Bool) (H : Nat→Bool) (D S R : Nat) (x y : Ctrl F P) (i : Nat) : Prop where
  frame : Frame x y S i
  cursor : y.index 12=source init D i
  plus : y.index 13=upper S i
  minus : y.index 14=lower S i
  count : y.index 15=i
  mask : y.index 17=R+i
  data : ∀j<i,Calculated init H D S x y j

structure Supply (init : Bool) (H : Nat→Bool) (D S R N : Nat) (x : Ctrl F P) : Prop where
  lo : 49≤R
  n : x.index 1=N
  zero : x.index 20=0
  anti : ∀i<N,source init D i+2≤S
  fresh : init=true → ∀i<N,H i=true
  bit : init=false → ∀i<N,x.index (R+i)=(H i).toNat

theorem Slice.extend (c : Slice init H D S R x y i) (room : source init D i+2≤S)
    (a : Applied y z init (H i)) : Slice init H D S R x z (i+1) := by
  have writes (k : Nat) (out : k<S+4*i ∨ S+4*(i+1)≤k) : z.value k=y.value k := by
    apply a.outside
    rw [c.plus,upper];omega
  have fixed (j : Nat) (l : j<i) :
      value z (upper S j)=value y (upper S j) ∧ value z (lower S j)=value y (lower S j) := by
    unfold upper lower value
    rw [writes _ (by omega),writes _ (by omega),writes _ (by omega),writes _ (by omega)]
    exact ⟨rfl,rfl⟩
  refine ⟨⟨fun _ h=>(a.ix _ h).trans (c.frame.ix _ h),a.field.trans c.frame.field,
    a.result.trans c.frame.result,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · intro k h
    exact (writes _ (by omega)).trans (c.frame.outside _ (by omega))
  · rw [a.source,c.cursor,source,source,Nat.succ_mul];omega
  · rw [a.upper,c.plus,upper,upper];omega
  · rw [a.lower,c.minus,lower,lower];omega
  · rw [a.count,c.count]
  · rw [a.mask,c.mask];omega
  intro j le
  by_cases same : j=i
  · subst j
    have p := a.plus
    have m := a.minus
    rw [c.plus,c.cursor,c.frame.before room,c.frame.later (i:=upper S i) (by unfold upper;omega)] at p
    rw [c.minus,c.cursor,c.frame.before room,c.frame.later (i:=lower S i) (by unfold lower;omega)] at m
    exact ⟨p,m⟩
  have hj : j<i := by omega
  have pair := fixed _ hj
  exact ⟨pair.1.trans (c.data j hj).plus,pair.2.trans (c.data j hj).minus⟩

#print axioms Slice.extend
end Cache
end PortGauge

