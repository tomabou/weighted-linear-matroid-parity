import PortChartGaugeReindexCell

/-! One indexed low-rank lookup and cursor advance. The newly written slot is beyond the allocation frontier, while every prior output and input cell remains unchanged. -/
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

def feed := block [.get 23 28,.inc 28,.inc 30]
def step (t : Table) := feed ;;ₚ output t ;;ₚ block [.inc 26]
def toll (t : Table) (w : Nat) := firstFee t w+10

theorem Output.stable (o : Output x y f) :
    Stable x y (x.index 26) (x.index 26+1) :=
  ⟨fun _ hi=>o.keep _ (by unfold Saved;unfold protectedAt at hi;omega),
    fun _ h m=>o.outside _ h (by omega),o.value,o.result⟩

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P}

theorem stepRun (sc : Scalars P) (b : Live t u s x)
    (maps : Maps x (physical u.n) rmap cmap)
    (cur : x.index 26=dest) (free : x.index 2≤dest)
    (row : x.index 22=rmap i) (col : x.index 28=x.index 25+j)
    (hj : j<physical u.n) :
    ∃ y,Runs sc u (step t) x y (toll t (width u.n)) ∧ Stable x y dest (dest+1) ∧
      y.index 22=x.index 22 ∧ y.index 26=dest+1 ∧ y.index 27=x.index 27 ∧
      y.index 28=x.index 28+1 ∧ y.index 29=x.index 29 ∧ y.index 30=x.index 30+1 ∧
      y.field dest=chart s (physical u.n) rmap cmap i j := by
  let z := after sc x [.get 23 28,.inc 28,.inc 30]
  have p : Runs sc u feed x z 3 := straight sc u x _
  have h : Stable x z dest dest := by
    refine ⟨?_,fun _ _ _=>rfl,rfl,rfl⟩; intro k hk; unfold protectedAt at hk
    simp only [z,after,act];repeat rw [set_ne _ _ (by omega)]
  obtain ⟨m,q,o⟩ := outputRun sc (h.live b free)
  let y := setI m 26 (m.index 26+1)
  have r : Runs sc u (block [.inc 26]) m y 1 := straight sc u m _
  have d : z.index 26=dest := cur
  have f := o.stable
  rw [d] at f
  have g : Stable m y dest dest :=
    ⟨fun _ a=>set_ne _ _ (by unfold protectedAt at a;omega),fun _ _ _=>rfl,rfl,rfl⟩
  have hold (k : Nat) (m₁ : 22≤k) (m₂ : k≠26) : y.index k=z.index k :=
    (set_ne _ _ m₂).trans (o.keep _ (by unfold Saved;omega))
  have zrow : z.index 22=rmap i := row
  have zcol : z.index 23=cmap j := by
    change x.index (x.index 28)=_
    rw [col,maps.cols _ hj]
  have val := o.data
  rw [d,zrow,zcol] at val
  exact ⟨y,(p.seq (q.seq r)).mono (by unfold toll;omega),
    (h.noop _ _).trans (f.trans (g.noop _ _)),hold _ (by decide) (by decide),
    by unfold y;rw [set_eq,o.keep _ (by unfold Saved;decide),d],hold _ (by decide) (by decide),
    hold _ (by decide) (by decide),hold _ (by decide) (by decide),hold _ (by decide) (by decide),val⟩

#print axioms stepRun
end Reroll
end PortGauge

