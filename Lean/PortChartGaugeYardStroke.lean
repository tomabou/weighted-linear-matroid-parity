import PortChartGaugeYardCredit
import PortChartGaugeYardNote

/-! Precise frame for writing an ordered subsequence. Masks and card headers are disjoint index intervals; only the card prices change on the value tape. -/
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
namespace Trim
variable {F P : Type} {u : Input F P} {t : Table} {d r : Nat} {x y z : Ctrl F P}
    {i j k n p : Nat} {ys : List Nat} {H : Nat→Bool} {rev : Bool} {s s₂ : Store F}
    {l : Nat} {a : Recipe .rect (2*l) (4*l+1)}

open PortChart.Replay (Untouched hop jumped hopRun)
open Seek (Query Ready Bank Cells)
variable {K A B J M N R E W : Nat} {q : Query P}


variable {S D L V U X T C : Nat} {rs cs xs : List Nat}

variable {rmap cmap : Nat→Nat} {dest : Nat} {mat : Nat→Nat→F}


open Deck (Gap key)
open Form (Raw Patch)
open Reroll (Item control Same routed)
variable {Z Y : Nat} {fs : Nat→Nat→Bool} {ks : List Nat}

open ForestLine.Executable (Proposal)
open PortChart.Exit (Harvest Annotated rack reserve)
open PortBatchArchive (Banks)
open PortChart.Exit.Reopen (tip)
open PortChart.Exit.Reopen.Gauge (row)
open PortChart.Exit.Reopen.Gauge.Device (rotate)
open StencilPivotQueue (Pairs)
open StencilClipSpec (agrees)
open ParityPriceDigits (count)
open ParityPrice (Lex)
open ParityPeelPass (Gate)
variable {h : Harvest F P} {S₀ : Labels} {B₀ N₀ : List Nat}
   {v : PortPrefix.Book F P} {r₀ : PortRoster.Roster} {xs₀ : Pairs} {d₀ : PortPivot.Bid}
   {resume : Nat} {w : Ctrl F P} {p₀ : Region} {b : Proposal F (Lex P)}

namespace Yard
open PortScanSort (levels)
open PortScanArena (Arena limit)
open PortFreshBank (top)
variable {R₀ Q : Nat}

namespace Ink
open PortChart.Exit (Books)
open PortTwin.Masks (Draft drafts)
variable {w₀ : Books P} {L₀ ks₀ : List Nat} {R₁ T₁ O N₀ P₀ H₀ : Nat} {copy : Bool}

def cold (i : Nat) : Prop := i<10 ∨ 20≤i ∧ i≤22 ∨ 24≤i ∧ i≤29 ∨ 31≤i ∧ i≤35 ∨ 49≤i

structure Stroke (x y : Ctrl F P) (w : Books P) (N n O J D : Nat) (ks : List Nat) : Prop where
  keep : ∀i,cold i → i<O ∨ O+N≤i → i<J ∨ J+7*ks.length≤i → i<D ∨ D+N*ks.length≤i →
    y.index i=x.index i
  val : ∀i,i<J ∨ J+7*ks.length≤i → y.value i=x.value i
  field : y.field=x.field
  res : y.result=x.result
  pairAt : ∀i,i<N/2 → pair y O i=if i∈ks then w.link i else pair x O i
  cards : drafts N n w y J D ks
  prices : charges y w.q J ks

structure Part (x y : Ctrl F P) (w : Books P) (N n O J D : Nat) (ks : List Nat) : Prop
    extends Stroke x y w N n O J D ks where
  endJ : y.index 23=J+7*ks.length
  endD : y.index 38=D+N*ks.length
  amount : y.index 30=x.index 30+ks.length

structure Span (x y : Ctrl F P) (w : Books P) (N n O J D : Nat) (ks : List Nat) (H₀ : Nat) : Prop
    extends Part x y w N n O J D ks where
  endH : y.index 36=H₀

theorem Stroke.small (f : Stroke x y w₀ N n O J D ks) (lo : 49≤O)
    (b : O≤J) (d : J≤D) (r : cold i) (l : i<49 ∨ i<O) : y.index i=x.index i :=
  f.keep i r (by omega) (by omega) (by omega)

theorem Stroke.items (f : Stroke x y w₀ N n O J D ks) (v : Items x w₀ T N n H₀ ys)
    (a : T≤O) (b : O≤J) (d : J≤D) : Items y w₀ T N n H₀ ys :=
  v.move (fun _ l _=>f.keep _ (by unfold cold;omega) (by omega) (by omega) (by omega))
    (fun _ _=>f.val _ (by omega))

theorem Stroke.zero (x : Ctrl F P) (w : Books P) (N n O J D : Nat) :
    Stroke x x w N n O J D [] :=
  ⟨fun _ _ _ _ _=>rfl,fun _ _=>rfl,rfl,rfl,fun _ _=>by simp,trivial,trivial⟩

theorem Stroke.chain (f : Stroke x y w₀ N n O J D [k])
    (g : Stroke y z w₀ N n O (J+7) (D+N) ks)
    (lo : 49≤O) (b : O+N≤J) (m : J+7*(ks.length+1)≤D) :
    Stroke x z w₀ N n O J D (k::ks) := by
  have a (i : Nat) (l : J≤i) (h : i<J+7) : z.index i=y.index i :=
    g.keep i (by unfold cold;omega) (by omega) (by omega) (by omega)
  have d (i : Nat) (l : D≤i) (h : i<D+N) : z.index i=y.index i :=
    g.keep i (by unfold cold;omega) (by omega) (by omega) (by omega)
  refine ⟨?_,?_,g.field.trans f.field,g.res.trans f.res,?_,⟨?_,g.cards⟩,⟨?_,g.prices⟩⟩
  · intro i r e h t
    rw [List.length_cons] at h t
    rw [Nat.mul_succ] at t
    exact (g.keep _ r e (by omega) (by omega)).trans (f.keep _ r e (by simp;omega) (by simp;omega))
  · intro i h
    rw [List.length_cons] at h
    exact (g.val _ (by omega)).trans (f.val _ (by simp;omega))
  · intro i h
    rw [g.pairAt _ h,f.pairAt _ h]
    by_cases e : i∈ks <;> simp [e]
  · have c:=f.cards.1
    exact ⟨(a _ (by omega) (by omega)).trans c.key,(a _ (by omega) (by omega)).trans c.ptr,
      fun _ h=>(d _ (by omega) (by omega)).trans (c.raw _ h),c.valid⟩
  rw [Deck.value,g.val _ (by omega),g.val _ (by omega)]
  exact f.prices.1

theorem Part.chain (f : Part x y w₀ N n O J D [k])
    (g : Part y z w₀ N n O (J+7) (D+N) ks)
    (lo : 49≤O) (b : O+N≤J) (m : J+7*(ks.length+1)≤D) :
    Part x z w₀ N n O J D (k::ks) := by
  refine ⟨f.toStroke.chain g.toStroke lo b m,?_,?_,?_⟩
  · rw [g.endJ,List.length_cons];omega
  · rw [g.endD,List.length_cons,Nat.mul_succ];omega
  rw [g.amount,f.amount,List.length_singleton,List.length_cons]
  omega

#print axioms Part.chain

end Ink

end Yard
end Trim
end PortGauge
