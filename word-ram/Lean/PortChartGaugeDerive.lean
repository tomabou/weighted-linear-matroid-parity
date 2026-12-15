import PortChartGaugeAnchor

/-! Matching the physical cell interval chosen by the orientation bit to the opposite ordered semantic axis. -/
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

open PortChart.Exit (Books)
open PortChart.Exit.Reopen (tip)
open PortChart.Exit.Reopen.Gauge (row)
open PortChart.Exit.Reopen.Gauge.Device (rotate)
variable {w : Books P} {ks : List Nat}

open PortChart.Exit.Reopen.Gauge.Device (query opposite GeometryList)
open ForestLine.Executable (Shelf)
variable {g : Shelf F}

structure Strips (x : Ctrl F P) (M N S T C L : Nat) (g : Shelf F) : Prop where
  low : M+N≤T
  mid : C=T+4*g.rows.length
  high : L=C+4*g.cols.length
  rows : Addresses M S x T g.rows
  cols : Addresses M S x C g.cols

theorem Strips.side (r : Strips x M N S T C L g) (w : Books P) (k : Nat) :
    M+N≤sideBegin (rotate w k) T C ∧
    sideEnd (rotate w k) C L≤L ∧
    sideEnd (rotate w k) C L=sideBegin (rotate w k) T C+4*(opposite g w k).length ∧
    Addresses M S x (sideBegin (rotate w k) T C) (opposite g w k) := by
  have a := r.low
  have b := r.mid
  have d := r.high
  cases z : row w k
  · simp only [rotate,sideBegin,sideEnd,opposite,z,Bool.not_false,Bool.false_eq_true,↓reduceIte]
    exact ⟨a,by omega,b,r.rows⟩
  simp only [rotate,sideBegin,sideEnd,opposite,z,Bool.not_true,Bool.false_eq_true,↓reduceIte]
  exact ⟨by omega,by omega,d,r.cols⟩

variable [IntModule P]

theorem Partial.geometry (a : Partial x N S E A w J k M T C L)
    (r : Strips x M N S T C L g) (before : L≤J) (last : J+7≤E) (limit : E≤A) :
    Geometry N M A S x (query w k) (opposite g w k) J := by
  have l := r.low
  have m := r.mid
  have n := r.high
  have h := a.base.first
  obtain ⟨lo,hi,stop,data⟩ := r.side w k
  exact ⟨by omega,by omega,a.base.pivot,a.target,a.base.mode,by omega,a.base.last,a.base.base.data,
    by rw [a.begin];exact lo,by rw [a.last];omega,
    by rw [a.begin,a.last];exact stop,by rw [a.begin];exact data,a.temp⟩

theorem Typed.ready (a : Typed x (physical u.n) S E A w M T C L J ks)
    (r : Strips x M (physical u.n) S T C L g) (before : L≤J) (last : J+7*ks.length=E) (limit : E≤A) :
    GeometryList u g w M A S x J ks := by
  induction ks generalizing J with
  | nil => trivial
  | cons k ks ih =>
    rw [List.length_cons] at last
    exact ⟨a.1.geometry r before (by omega) limit,ih a.2 (by omega) (by omega)⟩

#print axioms Typed.ready
end Form
end PortGauge

