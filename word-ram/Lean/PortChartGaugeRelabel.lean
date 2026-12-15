import PortChartGaugeArrayLocate

/-! Restore raw-even slots after canonical reindexing. The terminal selection bits are not recomputed: they are the actual bits from the pivot replay. -/
namespace PortGauge
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags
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

set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
namespace Polish
variable {F P : Type} {u : Input F P} {t : Table} {d r : Nat} {x y z : Ctrl F P}
    {i j k n p : Nat} {ys : List Nat} {H : Nat→Bool} {rev : Bool} {s s₂ : Store F}
    {l : Nat} {a : Recipe .rect (2*l) (4*l+1)}

open PortChart.Replay (Untouched hop jumped hopRun)
open Seek (Query Ready Bank Cells)
variable {K A B J M N R E W : Nat} {q : Query P}


variable {S D L V U X T C : Nat} {rs cs xs : List Nat}

variable {rmap cmap : Nat→Nat} {dest : Nat} {mat : Nat→Nat→F}

open Deck (Gap Guard Anchor Saved Changes Still Focus Source Copy key steer steerFee)
open StencilGaugeLane (flags)
open ParityPeelPass (Gate Pivot useR useC coeffR coeffC)
open ParityInsertFlow (rows cols)
open FiveStoreBudget (tick)
open PortTwin (Cursor)
variable {g : Gate Nat} {gs : List (Gate Nat)} {col : Bool}

open ParityPriceDigits (count)
open PortBatchArchive (Banks)
variable {d₀ : Bid} {S₀ : Labels} {B₀ : List Nat}

def relabel (t : Table) := locate t true ;;ₚ sequence 2
def labelFee (n g : Nat) := locateFee n g+(2+(g*7+1))

structure Labelled (t : Table) (u : Input F P) (x y : Ctrl F P) : Prop where
  base : y.index (header t+1)=x.index (header t+1)
  keep : ∀ i,49≤i → (i<positions t u ∨ extent t u≤i) → y.index i=x.index i
  field : y.field=x.field
  value : y.value=x.value
  result : y.result=x.result
  slots : ∀j<count u,y.index (positions t u+j)=2*j

theorem Labelled.banks (h : Labelled t u x y) (b : Banks t u d₀ S₀ x)
    (tag : Identifies u S₀ B₀) : Banks t u d₀ (initialLabels u B₀) y := by
  have low := lowFlag t u.n
  have st : positions t u=PortChart.flags t u.n+count u+2*(64*u.n) := rfl
  have e := archived t u.n
  have l := Deck.floor t u.n
  refine ⟨?_,b.manifest.move ?_,by rw [h.base];exact b.room⟩
  · intro j m
    exact ⟨by rw [h.keep _ (by omega) (by omega)];exact ((b.tracked.tags tag) _ m).trans ((Identifies.initial u B₀ j m).symm),h.slots j m⟩
  intro i lo hi
  exact h.keep i (by omega) (by omega)

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P}

theorem relabelRun (sc : Scalars P) (live : Live t u s x)
    (b : Banks t u d₀ S₀ x) :
    ∃ y,Runs sc u (relabel t) x y (labelFee u.n (count u)) ∧
      Labelled t u x y ∧ Live t u s y := by
  obtain ⟨v,p,h,ptr,limit⟩ := locateRun sc true live.live.dim b.manifest.pairs
  have hd := ceiling t
  have kl := Deck.floor t u.n
  have lo : key t u.n≤positions t u := by
    unfold positions queueBase PortChart.flags
    rw [archived];omega
  have ht : header t+1<positions t u := by have := Deck.span t u.n;omega
  obtain ⟨y,q,r⟩ := sequenceRun sc u 2 limit (show v.index 27=positions t u from ptr) (by omega)
  have eq (i : Nat) (a : 49≤i) (e : i<positions t u ∨ extent t u≤i) : y.index i=x.index i :=
    (r.patch.high a e).trans (h.same _ (by omega))
  refine ⟨y,p.seq q,⟨eq _ (by omega) (by omega),eq,r.patch.field.trans h.field,
    r.patch.val.trans h.val,r.patch.result.trans h.res,?_⟩,
    r.patch.live (h.live live) lo ?_⟩
  · intro j m;rw [r.written j m,Nat.mul_comm]
  rw [h.same _ (by omega)]
  exact b.room

#print axioms Labelled.banks
#print axioms relabelRun
end Polish
end PortGauge
