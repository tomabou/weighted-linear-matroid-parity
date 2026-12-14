import PortChartGaugeArea

/-! Shared immutable 13-word index header for the installed and positioned gate cards. The address is derived only from N and the fixed recipe, above the scan vault; the K,K+1 cursor remains free. -/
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

def control (t : Table) (n : Nat) := Deck.key t n+32*physical n
def seek (t : Table) := block [.lit 35 (header t+8)] ;;ₚ hop 35 1 44
def seekFee (n : Nat) := physical n*47+3

theorem controlEq (t : Table) (n : Nat) : control t n=header t+8+44*physical n := by
  rw [control,Deck.span];omega

theorem controlFloor (t : Table) (n : Nat) : 49≤control t n := by
  have := Deck.floor t n;unfold control;omega

structure Item (x : Ctrl F P) (Z J E B M T C L X Y V D S U : Nat) : Prop where
  start : x.index Z=J
  stop : x.index (Z+1)=E
  old : x.index (Z+2)=B
  mask : x.index (Z+3)=M
  rows : x.index (Z+4)=T
  cols : x.index (Z+5)=C
  boundary : x.index (Z+6)=L
  labels : x.index (Z+7)=X
  colLabels : x.index (Z+8)=Y
  endLabels : x.index (Z+9)=V
  signed : x.index (Z+10)=D
  cache : x.index (Z+11)=S
  queue : x.index (Z+12)=U

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P}

theorem seekRun (sc : Scalars P) (t : Table) (u : Input F P)
    (size : x.index 1=physical u.n) :
    ∃ y,Runs sc u (seek t) x y (seekFee u.n) ∧ Untouched x y 11 35 ∧
      y.index 35=control t u.n ∧ ∀i,i≠11 → i≠35 → y.index i=x.index i := by
  let m := setI x 35 (header t+8)
  have p : Runs sc u (block [.lit 35 (header t+8)]) x m 1 := straight sc u x _
  have d : m.index 1=physical u.n := size
  let y := jumped m 35 44 (m.index 1)
  have q : Runs sc u (hop 35 1 44) m y (m.index 1*47+2) :=
    hopRun sc u m _ _ _ (by decide) (by decide) (by decide)
  have keep (i : Nat) (hi : i≠11) (hj : i≠35) : y.index i=x.index i := by
    unfold y jumped;rw [set_ne _ _ hi,set_ne _ _ hj];exact set_ne _ _ hj
  refine ⟨y,(p.seq q).mono (by rw [seekFee,d];omega),
    ⟨fun _ h=>keep _ (by omega) (by omega),rfl,rfl,rfl⟩,?_,keep⟩
  unfold y jumped;rw [set_ne _ _ (by decide),set_eq,d,controlEq,Nat.mul_comm _ 44];rfl

#print axioms seekRun
end Reroll
end PortGauge

