import PortChartGaugeRawRun

/-! A canonical post-pivot chart is written immediately after the live factor arrays. Distinct row and column maps use out-of-range sentinels for inactive coordinates. All such coordinates are actually zeroed, not merely ignored. -/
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
namespace Reroll
variable {F P : Type} {u : Input F P} {t : Table} {d r : Nat} {x y z : Ctrl F P}
    {i j k n p : Nat} {ys : List Nat} {H : Nat→Bool} {rev : Bool} {s s₂ : Store F}
    {l : Nat} {a : Recipe .rect (2*l) (4*l+1)}

open PortChart.Replay (Untouched hop jumped hopRun)
open Seek (Query Ready Bank Cells)
variable {K A B J M N R E W : Nat} {q : Query P}

open Deck (Addresses Geometry)
open Cache (upper lower)
variable {S D L V U X T C : Nat} {rs cs xs : List Nat}

variable {rmap cmap : Nat→Nat} {dest : Nat} {mat : Nat→Nat→F}

def protectedAt (i : Nat) := i<7 ∨ i=9 ∨ i=24 ∨ i=25 ∨ 31≤i

structure Stable (x y : Ctrl F P) (B E : Nat) : Prop where
  regs : ∀ i,protectedAt i → y.index i=x.index i
  field : ∀ i,3≤i → i<B ∨ E≤i → y.field i=x.field i
  value : y.value=x.value
  result : y.result=x.result

theorem Stable.refl (x : Ctrl F P) (B E : Nat) : Stable x x B E :=
  ⟨fun _ _=>rfl,fun _ _ _=>rfl,rfl,rfl⟩

theorem Stable.extend (a : Stable x y B D) (b : Stable y z D E)
    (lo : B≤D) (hi : D≤E) : Stable x z B E :=
  ⟨fun _ m=>(b.regs _ m).trans (a.regs _ m),
    fun _ h m=>(b.field _ h (by omega)).trans (a.field _ h (by omega)),
    b.value.trans a.value,b.result.trans a.result⟩

theorem Stable.noop (a : Stable x y B B) (L U : Nat) : Stable x y L U :=
  ⟨a.regs,fun _ m _=>a.field _ m (by omega),a.value,a.result⟩

theorem Stable.trans (a : Stable x y B E) (b : Stable y z B E) : Stable x z B E :=
  ⟨fun _ m=>(b.regs _ m).trans (a.regs _ m),
    fun _ h m=>(b.field _ h m).trans (a.field _ h m),
    b.value.trans a.value,b.result.trans a.result⟩

structure Maps (x : Ctrl F P) (N : Nat) (rmap cmap : Nat→Nat) : Prop where
  rlo : 49≤x.index 24
  clo : 49≤x.index 25
  rows : ∀i<N,x.index (x.index 24+i)=rmap i
  cols : ∀j<N,x.index (x.index 25+j)=cmap j

theorem Maps.move (a : Maps x N rmap cmap) (b : Stable x y B E) :
    Maps y N rmap cmap := by
  have r := b.regs 24 (by unfold protectedAt;decide)
  have c := b.regs 25 (by unfold protectedAt;decide)
  refine ⟨by rw [r];exact a.rlo,by rw [c];exact a.clo,?_,?_⟩
  · intro i hi;have := a.rlo
    rw [r,b.regs _ (by unfold protectedAt;omega)];exact a.rows _ hi
  intro i hi;have := a.clo
  rw [c,b.regs _ (by unfold protectedAt;omega)];exact a.cols _ hi

variable [Field F]

def cell (s : Store F) (N i j : Nat) := if i<N ∧ j<N then eval s i j else 0
def chart (s : Store F) (N : Nat) (rmap cmap : Nat→Nat) (i j : Nat) :=
  cell s N (rmap i) (cmap j)

theorem Stable.live (h : Stable x y B E) (b : Live t u s x)
    (lo : x.index 2≤B) : Live t u s y := by
  let m : RollCode.Tape F := {(tape x) with mem:=y.field}
  have e : Preserve (tape x) m := ⟨fun _ _=>rfl,fun _ l k=>h.field _ l (.inl (Nat.lt_of_lt_of_le k lo))⟩
  have f := e.live b
  have hd := ceiling t
  have bound := bounds b
  change header t+8≤Deck.key t u.n ∧ Deck.key t u.n≤x.index (header t+1) at bound
  refine StencilPivotWindow.keep f ?_ (fun _ _=>rfl)
  intro i k
  change i<7 ∨ i=9 ∨ header t≤i ∧ i<Deck.key t u.n ∨ x.index (header t+1)≤i at k
  exact h.regs _ (by unfold protectedAt;omega)

theorem dimensions (b : Live t u s x) :
    3≤x.index (header t+1) ∧ RollRoute.reserve t≤x.index (header t+1) ∧
    x.index (header t+1)+physical u.n*physical u.n≤x.index 2 ∧
    x.index 1=physical u.n ∧ 0<u.n := by
  have pos := Nat.lt_of_lt_of_le b.live.positive b.live.narrow
  have dim : x.index 1=physical u.n := b.live.factors.dim
  have f := b.live
  have := StencilBufferIO.floor t
  have := f.free
  have := f.apart
  have := f.order.base
  have := f.order.left
  have := f.order.right
  have := f.order.factors
  have := f.factors.leftSpace
  have := f.factors.rightSpace
  have := (f.base 0 pos 0 pos).1
  simp only [tape,physical,Nat.zero_mul,Nat.add_zero] at *
  omega

#print axioms Stable.live
#print axioms dimensions
end Reroll
end PortGauge

