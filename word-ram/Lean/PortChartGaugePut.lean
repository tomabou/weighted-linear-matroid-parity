import PortChartGaugeArea

/-! Writing one index word and advancing the common cursor, with exact charging and a disjoint footprint. -/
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

def write (r step : Nat) := block [.save 27 r] ;;ₚ Replay.many 27 step

theorem writeRun (sc : Scalars P) (u : Input F P) (r step : Nat)
    (pos : x.index 27=J) (lo : 49≤J) :
    ∃ y,Runs sc u (write r step) x y (1+step) ∧ Patch x y J (J+1) ∧
      y.index 27=J+step ∧ y.index J=x.index r ∧
      ∀i,i≠27 → i≠J → y.index i=x.index i := by
  let v := setI x J (x.index r)
  have a : Runs sc u (block [.save 27 r]) x v 1 := by
    rw [show v=setI x (x.index 27) (x.index r) by rw [pos]]
    exact straight sc u x [.save 27 r]
  let y := setI v 27 (v.index 27+step)
  have keep (i : Nat) (m : i≠27) (n : i≠J) : y.index i=x.index i := by
    unfold y v; rw [set_ne _ _ m,set_ne _ _ n]
  refine ⟨y,a.seq (Replay.manyRun sc u v 27 step),
    ⟨fun _ h b=>keep _ (by unfold fixed at h;omega) (by omega),rfl,rfl,rfl⟩,?_,?_,keep⟩
  · unfold y v
    rw [set_eq,set_ne _ _ (by omega),pos]
  unfold y v
  rw [set_ne _ _ (by omega),set_eq]

#print axioms writeRun
end Form
end PortGauge

