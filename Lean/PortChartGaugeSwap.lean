import PortChartGaugeCanonical
import PortChartGaugeArchived

/-! The product of the actually emitted transpositions is the live slot map. The proof uses disjoint original row and column names, not a matching supplied by the caller. -/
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

open PortChart.Exit (Annotated rack rackRows rackCols pivotPositions)
open PortChart.SlotReplay (view)
open PortSlotBijection (slot)
open ForestLine.Executable (Proposal)
open StencilClipSpec (agrees)
open ParityPeelMixed (pad)
open PortPivotSeries (ambient Legal)
open StencilPivotQueue (Pairs)
variable {Q : Type} {G : ParityBR.Graph Nat} {R Z : List Nat}
    {S₀ : Labels} {b : Proposal F Q} {xs₀ : Pairs}

open PortSlotBijection (Disjoint swap change advance)
open PortChart.Logical (initial)

def swaps : Pairs→Nat→Nat
  | [],k => k
  | (d,r)::us,k => swaps us (swap d r k)

def names (xs₀ : Pairs) := (xs₀.map Prod.fst)++(xs₀.map Prod.snd)
theorem exchange (safe : Disjoint S₀) (nd : (names xs₀).Nodup)
    (front : ∀d∈xs₀.map Prod.fst,S₀ d=⟨true,d⟩)
    (rear : ∀r∈xs₀.map Prod.snd,S₀ r=⟨false,r⟩)
    (k : Nat) :
    slot (travel S₀ xs₀) k=swaps xs₀ (slot S₀ k) := by
  induction xs₀ generalizing S₀ with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨d,r⟩ := p
    have hd : S₀ d=⟨true,d⟩ := front _ List.mem_cons_self
    have hr : S₀ r=⟨false,r⟩ := rear _ List.mem_cons_self
    have ed : slot S₀ d=d := by rw [slot,hd]
    have er : slot S₀ r=r := by rw [slot,hr]
    have row : (S₀ d).row=true := by rw [hd]
    have col : (S₀ r).row=false := by rw [hr]
    have step := change safe row col k
    have ok := PortSlotBijection.advance safe row col
    rw [ed,er] at step ok
    have after : (names xs).Nodup := by
      simp only [names,List.map_cons,List.nodup_append,List.nodup_cons,List.mem_cons] at nd ⊢
      grind
    rw [travel,swaps,←step]
    apply ih ok after
    · intro i hi
      have ne : i≠d := by
        simp only [names,List.map_cons,List.nodup_append,List.nodup_cons] at nd
        grind
      simp [switchAll,front i (List.mem_cons_of_mem _ hi),Position.switch,ne]
    intro i hi
    have ne : i≠r := by
      simp only [names,List.map_cons,List.nodup_append,List.nodup_cons] at nd
      grind
    simp [switchAll,rear i (List.mem_cons_of_mem _ hi),Position.switch,ne]

theorem ordered (safe : (R++Z).Nodup)
    (front : xs₀.map Prod.fst ⊆ R) (rear : xs₀.map Prod.snd ⊆ Z)
    (nd : (names xs₀).Nodup) (i : Nat) :
    slot (travel (initial R) xs₀) i=swaps xs₀ i := by
  refine exchange (PortSlotBijection.start R) nd ?_ ?_ i
  · intro d h;simp [initial,front h]
  intro r h
  have out : r∉R := fun m=>(List.nodup_append.mp safe).2.2 _ m _ (rear h) rfl
  simp [initial,out]

variable [Field F] [DecidableEq F] [IntModule Q] [LE Q] [LT Q]

theorem actualSlot (a : Annotated b G)
    (rp : (xs₀.map Prod.fst).Perm (b.X++b.C)) (cp : (xs₀.map Prod.snd).Perm (b.Y++b.T)) (i : Nat) :
    slot (pivotPositions b xs₀) i=swaps xs₀ i :=
  ordered a.grid (List.Subset.trans rp.subset a.extendedCut.2.2.1)
    (List.Subset.trans cp.subset a.extendedCut.2.2.2)
    ((rp.append cp).nodup_iff.mpr (ParityAugment.disjoint a.plan.labels)) i

#print axioms actualSlot
end Reroll
end PortGauge

