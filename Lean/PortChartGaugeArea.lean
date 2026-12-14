import PortChartGaugeDrive

/-! Writable blocks for the ordered axis-address pass. Only private volatile words and the declared half-open index interval change. Raw prices, matrix bank and answer are untouched. -/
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

def fixed (i : Nat) := i<11 ∨ 12≤i ∧ i≤26 ∨ 40≤i

structure Patch (x y : Ctrl F P) (L E : Nat) : Prop where
  ix : ∀i,fixed i → i<L ∨ E≤i → y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  result : y.result=x.result

theorem Patch.refl (x : Ctrl F P) (L E : Nat) : Patch x x L E :=
  ⟨fun _ _ _=>rfl,rfl,rfl,rfl⟩

theorem Patch.trans (a : Patch x y L E) (b : Patch y z L E) : Patch x z L E :=
  ⟨fun _ m k=>(b.ix _ m k).trans (a.ix _ m k),b.field.trans a.field,b.val.trans a.val,
    b.result.trans a.result⟩

theorem Patch.append (a : Patch x y L J) (b : Patch y z T E)
    (l : L≤T) (e : J≤E) : Patch x z L E :=
  ⟨fun _ m k=>(b.ix _ m (by omega)).trans (a.ix _ m (by omega)),b.field.trans a.field,
    b.val.trans a.val,b.result.trans a.result⟩

theorem Patch.widen (a : Patch x y L E) (low : T≤L) (high : E≤A) : Patch x y T A :=
  ⟨fun _ m k=>a.ix _ m (by omega),a.field,a.val,a.result⟩

theorem Patch.low (a : Patch x y L E) (l : 49≤L) (m : i≤26) (n : i≠11) :
    y.index i=x.index i := a.ix _ (by unfold fixed;omega) (by omega)

theorem Patch.high (a : Patch x y L E) (l : 49≤i) (m : i<L ∨ E≤i) :
    y.index i=x.index i := a.ix _ (by unfold fixed;omega) m

variable [Field F]
theorem Patch.live (h : Patch x y L E) (b : Live t u s x)
    (lo : Deck.key t u.n≤L) (hi : E≤x.index (header t+1)) : Live t u s y := by
  have bot := Deck.floor t u.n
  have mid := ceiling t
  have top : Deck.key t u.n≤x.index (header t+1) := (bounds b).2
  refine StencilPivotWindow.keep b ?_ (fun i _=>congrFun h.field i)
  intro i k
  change i<7 ∨ i=9 ∨ header t≤i ∧ i<Deck.key t u.n ∨ x.index (header t+1)≤i at k
  by_cases e : i<7 ∨ i=9
  · exact h.low (by omega) (by omega) (by omega)
  exact h.high (by omega) (by omega)

variable [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem hopped (sc : Scalars P) (u : Input F P) (x : Ctrl F P)
    (d s k : Nat) (hd : 27≤d ∧ d<40) (hs : s≠11) (e : d≠s) (L E : Nat) :
    ∃ y,Runs sc u (hop d s k) x y (x.index s*(k+3)+2) ∧ Patch x y L E ∧
      y.index d=x.index d+x.index s*k ∧ ∀i,i≠d → i≠11 → y.index i=x.index i := by
  let y := jumped x d k (x.index s)
  have keep (i : Nat) (m : i≠d) (n : i≠11) : y.index i=x.index i := by
    rw [show y=jumped x d k (x.index s) from rfl,jumped,set_ne _ _ n,set_ne _ _ m]
  exact ⟨y,hopRun sc u x d s k e (by omega) hs,
    ⟨fun _ h _=>keep _ (by unfold fixed at h;omega) (by unfold fixed at h;omega),rfl,rfl,rfl⟩,
    by rw [show y=jumped x d k (x.index s) from rfl,jumped,set_ne _ _ (by omega),set_eq],keep⟩

#print axioms Patch.live
#print axioms hopped
end Form
end PortGauge

