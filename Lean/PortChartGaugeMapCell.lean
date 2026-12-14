import PortChartGaugeMembership

/-! Evaluating one route-table slot by actual membership and archive replay. A raw mask or compacted lookup result cannot substitute for the ordered active labels. -/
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

open PortSlotBijection (swap)
open StencilPivotQueue (Pairs words)
open Form (Patch Raw)
variable {us : Pairs} {Y Z : Nat}

variable {side : Bool}

structure Source (x : Ctrl F P) (side : Bool) (N B Y : Nat) (ys : List Nat) (us : Pairs) : Prop where
  dim : x.index 1=N
  a : x.index 12=B
  b : x.index 13=B+2*us.length
  first : x.index (loReg side)=Y
  last : x.index (hiReg side)=Y+ys.length
  low : 49≤B
  high : 49≤Y
  data : Raw x Y ys
  pivots : words (tape x) B us

theorem Source.move (s : Source x side N B Y ys us) (h : Patch x y T E)
    (before : B+2*us.length≤T) (after : E≤Y) : Source y side N B Y ys us := by
  have lo := s.low
  have p := loRegBound side
  have q := hiRegBound side
  have low : 49≤T := by omega
  exact ⟨(h.low low (by decide) (by decide)).trans s.dim,
    (h.low low (by decide) (by decide)).trans s.a,(h.low low (by decide) (by decide)).trans s.b,
    (h.low low (by omega) (by omega)).trans s.first,(h.low low (by omega) (by omega)).trans s.last,
    lo,s.high,s.data.keep h s.high after,
    StencilPivotQueue.copy s.pivots (fun _ l b=>h.high (by omega) (by omega))⟩

def routed (N : Nat) (ys : List Nat) (us : Pairs) (i : Nat) :=
  swaps us (if i∈ys then i else N)

def aim (side : Bool) := lookup side ;;ₚ block [.mov 29 12] ;;ₚ turnAll
def emitSlot := Form.write 31 1 ;;ₚ block [.inc 28]
def mapCell (side : Bool) := aim side ;;ₚ emitSlot
def cellCost (L m : Nat) := 7*L+13*m+8
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P}

theorem aimRun (sc : Scalars P) (u : Input F P) (s : Source x side N B Y ys us)
    (idx : x.index 28=i) :
    ∃ y,Runs sc u (aim side) x y (7*ys.length+13*us.length+5) ∧
      Quiet x y ∧ y.index 31=routed N ys us i := by
  obtain ⟨m,p,f,d⟩ := lookupRun sc u side s.data s.high idx s.dim s.first s.last
  let z := setI m 29 (m.index 12)
  have a : Runs sc u (block [.mov 29 12]) m z 1 := straight sc u m _
  have h : Quiet x z :=
    f.link ⟨fun _ h=>set_ne _ _ (by omega),rfl,rfl,rfl⟩
  have cur : z.index 29=B := (f.same _ (by decide)).trans s.a
  obtain ⟨y,q,g,t⟩ := swapsRun sc u (h.words s.low s.pivots) s.low cur
    ((h.same _ (by decide)).trans s.b)
  exact ⟨y,(p.seq (a.seq q)).mono (by omega),h.link g,by rw [t,routed,←d];rfl⟩

theorem mapCellRun (sc : Scalars P) (u : Input F P) (s : Source x side N B Y ys us)
    (idx : x.index 28=i) (dst : x.index 27=T) (lo : 49≤T) :
    ∃ y,Runs sc u (mapCell side) x y (cellCost ys.length us.length) ∧
      Patch x y T (T+1) ∧ y.index 28=i+1 ∧ y.index 27=T+1 ∧
      y.index T=routed N ys us i := by
  obtain ⟨m,p,f,d⟩ := aimRun sc u s idx
  obtain ⟨z,q,h,c,v,k⟩ := Form.writeRun sc u 31 1 ((f.same _ (by decide)).trans dst) lo
  let y := setI z 28 (z.index 28+1)
  have r : Runs sc u (block [.inc 28]) z y 1 := straight sc u z _
  have g : Patch z y T (T+1) :=
    ⟨fun _ j _=>set_ne _ _ (by unfold Form.fixed at j;omega),rfl,rfl,rfl⟩
  exact ⟨y,(p.seq (q.seq r)).mono (by unfold cellCost;omega),
    (f.patch _ _).trans (h.trans g),
    by unfold y; rw [set_eq,k 28 (by decide) (by omega),f.same _ (by decide),idx],c,
    by unfold y;rw [set_ne _ _ (by omega),v,d]⟩

#print axioms mapCellRun
end Reroll
end PortGauge

