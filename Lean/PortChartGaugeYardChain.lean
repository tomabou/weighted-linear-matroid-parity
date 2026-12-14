import PortChartGaugeYardChoice

/-! Stability under concatenation of the two passes, including retention of old charges after the new strip is written. -/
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

theorem joinCards (v : drafts N n w₀ x J D ks)
    (a : drafts N n w₀ x (J+7*ks.length) (D+N*ks.length) ys) :
    drafts N n w₀ x J D (ks++ys) := by
  induction ks generalizing J D with
  | nil=> simpa using a
  | cons k ks ih=>
    rw [List.length_cons,Nat.mul_succ N,show D+(N*ks.length+N)=D+N+N*ks.length by omega,
      show J+7*(ks.length+1)=J+7+7*ks.length by omega] at a
    exact ⟨v.1,ih v.2 a⟩

theorem joinFees (v : charges x w₀.q J ks)
    (a : charges x w₀.q (J+7*ks.length) ys) :
    charges x w₀.q J (ks++ys) := by
  induction ks generalizing J with
  | nil=>simpa using a
  | cons k ks ih=>
    rw [List.length_cons,show J+7*(ks.length+1)=J+7+7*ks.length by omega] at a
    exact ⟨v.1,ih v.2 a⟩

theorem keepFees (v : charges x w₀.q J ks)
    (f : ∀i,J≤i → i<J+7*ks.length → y.value i=x.value i) :
    charges y w₀.q J ks := by
  induction ks generalizing J with
  | nil=>trivial
  | cons k ks ih=>
    rw [List.length_cons] at f
    exact ⟨by rw [Deck.value,f _ (by omega) (by omega),f _ (by omega) (by omega)];exact v.1,
      ih v.2 (fun _ _ _=>f _ (by omega) (by omega))⟩

theorem Part.append (f : Part x y w₀ N n O J D ks)
    (g : Part y z w₀ N n O (J+7*ks.length) (D+N*ks.length) ys)
    (lo : 49≤O) (b : O+N≤J) (m : J+7*(ks.length+ys.length)≤D) :
    Part x z w₀ N n O J D (ks++ys) := by
  have a (i : Nat) (l : J≤i) (h : i<J+7*ks.length) : z.index i=y.index i :=
    g.keep i (by unfold cold;omega) (by omega) (by omega) (by omega)
  have d (i : Nat) (l : D≤i) (h : i<D+N*ks.length) : z.index i=y.index i :=
    g.keep i (by unfold cold;omega) (by omega) (by omega) (by omega)
  refine ⟨⟨?_,?_,g.field.trans f.field,g.res.trans f.res,?_,
    joinCards (f.cards.keep a d) g.cards,
    joinFees (keepFees f.prices (fun _ _ _=>g.val _ (by omega))) g.prices⟩,?_,?_,?_⟩
  · intro i r e h t
    rw [List.length_append] at h t
    rw [Nat.mul_add] at t
    exact (g.keep _ r e (by omega) (by omega)).trans (f.keep _ r e (by omega) (by omega))
  · intro i h
    rw [List.length_append] at h
    exact (g.val _ (by omega)).trans (f.val _ (by omega))
  · intro i h
    rw [g.pairAt _ h,f.pairAt _ h]
    by_cases e : i∈ys <;> simp [e]
  · rw [g.endJ,List.length_append];omega
  · rw [g.endD,List.length_append,Nat.mul_add];omega
  rw [g.amount,f.amount,List.length_append]
  omega

#print axioms Part.append

end Ink

end Yard
end Trim
end PortGauge
