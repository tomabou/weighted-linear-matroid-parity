import PortChartGaugePaid
import PortPriceBankCore
import StencilPivotWindow

/-! Frame for the linear post-pivot gauge search. The probe may change its ordinary Stencil scratch words and the cursor bank but neither the caller frame nor any price. -/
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
namespace Seek
variable {F P : Type} {u : Input F P} {t : Table} {d r : Nat} {x y z : Ctrl F P}
    {i j k n p : Nat} {ys : List Nat} {H : Nat→Bool} {rev : Bool} {s s₂ : Store F}
    {l : Nat} {a : Recipe .rect (2*l) (4*l+1)}

def Fixed (i : Nat) := i<7 ∨ i=9 ∨ (24≤i ∧ i≤29) ∨ 36≤i

structure Window (x y : Ctrl F P) : Prop where
  keep : ∀i,Fixed i → y.index i=x.index i
  mem : ∀i,3≤i → i<x.index 2 → y.field i=x.field i
  value : y.value=x.value
  result : y.result=x.result

theorem Window.refl (x : Ctrl F P) : Window x x := ⟨fun _ _=>rfl,fun _ _ _=>rfl,rfl,rfl⟩

theorem Window.trans (a : Window x y) (b : Window y z) : Window x z :=
  ⟨fun _ h=>(b.keep _ h).trans (a.keep _ h),
   fun _ lo hi=>(b.mem _ lo (by rw [a.keep _ (by unfold Fixed;decide)];exact hi)).trans
     (a.mem _ lo hi),b.value.trans a.value,b.result.trans a.result⟩

theorem Window.read (a : Window x y) (h : Fixed i) (g : Fixed j) :
    PriceBank.read y (ptrs i j)=PriceBank.read x (ptrs i j) := by
  simp only [PriceBank.read,ptrs,Adr.atReg,a.keep _ h,a.keep _ g,a.value]

variable [Field F]

theorem Window.returned (w : Window x y) (b : Live t u s x) : Returned t u s x y := by
  let m : RollCode.Tape F := {(tape x) with mem:=y.field}
  have e : Preserve (tape x) m := ⟨fun _ _=>rfl,w.mem⟩
  have a := e.live b
  have f := e.frame b
  have high := ceiling t
  have reg := bounds b
  change header t+8≤directory t u.n+physical u.n*9 ∧
    directory t u.n+physical u.n*9≤x.index (header t+1) at reg
  refine ⟨StencilPivotWindow.keep a ?_ (fun _ _=>rfl),?_,w.value,w.result⟩
  · intro i h
    change i<7 ∨ i=9 ∨ header t≤i ∧ i<directory t u.n+physical u.n*9 ∨
      x.index (header t+1)≤i at h
    exact w.keep _ (by unfold Fixed;omega)
  refine ⟨Nat.le_of_eq (w.keep _ (by unfold Fixed;decide)).symm,f.keep,
    ⟨w.keep _ (by unfold Fixed;omega),w.keep _ (by unfold Fixed;omega)⟩,
    fun i lo _=>w.keep i (by unfold Fixed;omega),Nat.le_of_eq (w.keep _ (by unfold Fixed;omega)).symm⟩

#print axioms Window.returned
end Seek
end PortGauge

