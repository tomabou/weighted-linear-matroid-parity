import PortChartGaugeCard

/-! Interface between scratch mask copies, the pivot-loop cursor and the long-lived post-pivot arena. No rank update can change cursor data or the immutable deck. The caller's manifest at K+2 is untouched. -/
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

def key (t : Table) (n : Nat) := directory t n+physical n*9

theorem span (t : Table) (n : Nat) : key t n=header t+8+physical n*12 := by
  unfold key directory physical;omega

theorem floor (t : Table) (n : Nat) : 49≤key t n := by
  have := ceiling t
  rw [span];omega

structure Gap (t : Table) (u : Input F P) (M A : Nat) (x : Ctrl F P) : Prop where
  lo : key t u.n+2≤M
  hi : M+physical u.n≤A
  top : A≤x.index (header t+1)

structure Changes (t : Table) (u : Input F P) (M : Nat) (x y : Ctrl F P) : Prop where
  fixed : ∀i,(i<7 ∨ i=9 ∨ 49≤i) → i≠key t u.n →
    (i<M ∨ M+physical u.n≤i) → y.index i=x.index i
  field : y.field=x.field
  value : y.value=x.value
  result : y.result=x.result

structure Guard (t : Table) (u : Input F P) (M A : Nat) (x y : Ctrl F P) : Prop where
  alloc : x.index (header t+1)≤y.index (header t+1)
  keep : ∀i,key t u.n+1≤i → i<A → i<M ∨ M+physical u.n≤i → y.index i=x.index i
  field : ∀ i,RollRoute.reserve t≤i → i<A → y.field i=x.field i
  value : y.value=x.value
  result : y.result=x.result

theorem Gap.low (g : Gap t u M A x) : 49≤M := by
  have := floor t u.n; have := g.lo;omega

theorem Guard.still (g : Gap t u M A x) (a : Guard t u M A x y) :
    Still (M+physical u.n) A x y :=
  ⟨fun _ lo hi=>a.keep _ (by have := g.lo;omega) hi (.inr lo),a.value⟩

theorem Guard.gap (a : Guard t u M A x y) (g : Gap t u M A x) : Gap t u M A y :=
  ⟨g.lo,g.hi,Nat.le_trans g.top a.alloc⟩

theorem Guard.refl (x : Ctrl F P) : Guard t u M A x x :=
  ⟨Nat.le_refl _,fun _ _ _ _=>rfl,fun _ _ _=>rfl,rfl,rfl⟩

theorem Guard.trans (a : Guard t u M A x y) (b : Guard t u M A y z) : Guard t u M A x z :=
  ⟨Nat.le_trans a.alloc b.alloc,fun _ lo hi f=>(b.keep _ lo hi f).trans (a.keep _ lo hi f),
    fun _ lo hi=>(b.field _ lo hi).trans (a.field _ lo hi),
    b.value.trans a.value,b.result.trans a.result⟩

theorem Changes.trans (a : Changes t u M x y) (b : Changes t u M y z) : Changes t u M x z :=
  ⟨fun _ h e l=>(b.fixed _ h e l).trans (a.fixed _ h e l),b.field.trans a.field,
    b.value.trans a.value,b.result.trans a.result⟩

theorem Changes.guard (a : Changes t u M x y) (g : Gap t u M A x) : Guard t u M A x y := by
  have h := ceiling t
  have p := g.lo
  have c := span t u.n
  exact ⟨Nat.le_of_eq (a.fixed _ (by omega) (by omega) (by omega)).symm,
    fun i l _ e=>a.fixed i (by omega) (by omega) e,
    fun _ _ _=>by rw [a.field],a.value,a.result⟩

theorem Patch.changes (a : Patch M (physical u.n) x y) : Changes t u M x y :=
  ⟨fun _ e _ l=>a.keep _ (by omega) l,a.mem,a.value,a.result⟩

variable [Field F]

theorem Changes.buffer (a : Changes t u M x y) (g : Gap t u M A x)
    (b : Live t u s x) : Live t u s y := by
  have h := ceiling t
  have bot := floor t u.n
  have p := g.lo
  have l := g.hi
  have hi := g.top
  refine StencilPivotWindow.keep b ?_ (fun i _=>congrFun a.field i)
  intro i e
  change i<7 ∨ i=9 ∨ header t≤i ∧ i<key t u.n ∨ x.index (header t+1)≤i at e
  exact a.fixed _ (by omega) (by omega) (by omega)

theorem returned (r : Returned t u s x y) (g : Gap t u M A x) :
    Guard t u M A x y ∧ y.index (key t u.n)=x.index (key t u.n) := by
  have top := g.top
  have k : key t u.n<A := by have := g.lo;have := g.hi;omega
  refine ⟨⟨r.frame.base,?_,?_,r.value,r.result⟩,r.frame.free _ (Nat.le_refl _) (Nat.lt_of_lt_of_le k top)⟩
  · intro i l hi _
    exact r.frame.free _ (Nat.le_trans (Nat.le_succ _) l) (Nat.lt_of_lt_of_le hi top)
  intro i lo hi
  exact r.frame.keep _ lo (Nat.lt_of_lt_of_le hi top)

#print axioms Changes.buffer
#print axioms returned
end Deck
end PortGauge

