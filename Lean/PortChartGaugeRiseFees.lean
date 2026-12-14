import PortChartGaugeRiseShift
import PortRefreshMotion

/-! Abstract transfer from literally written post-motion q slots. The descriptor order and the historical labels are not logically reissued. -/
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

namespace Files
open PortChart.Exit (Books)
open PortChart.Exit.Compact (Alias ledger)
open PortArm (owner slot Directory)
open PortRole (bank)
open PortScanArena (mark)
open PortSignedCap (roleAt)
open PortGauge.Trim.Pack (Stamped Seal)
variable {F₀ D₀ S₁ M₁ C₁ R₁ Q₁ H₀ T₀ : Nat} {v₀ : Books P}
    {a₀ b₀ : Alias} {d₁ : ForestLine.Executable.Desk F P} {f : Nat→Nat}
    {ms : Nat→Option Nat}

variable {past : Nat→Nat}
open PortSignedCap (exclude)

namespace Repair
variable {a' b' t' m' h' n' : Nat} {ptr orig aux : Nat→Nat} {α : Ctrl F P}

open PortRefresh (Plan)
open PortArm.Donor (Tagged)
open ForestLine.Executable (Desk)
open PortSignedCap (Advanced)
variable {rr : PortRoster.Roster} {v₁ : Books P} {ms₁ : Nat→Option Nat}
set_option linter.unusedSectionVars false

structure Retained (v₀ v₁ : Books P) : Prop where
  order : v₁.cs=v₀.cs
  old : ∀i∈v₀.cs,v₁.link i=v₀.link i ∧ v₁.sets i=v₀.sets i

theorem charged (h : Home x n R V v₀ f past) (e : Retained v₀ v₁)
    (same : ∀i,V≤i→i<V+16*physical n+physical n*physical n→y.index i=x.index i)
    (fees : ∀k∈v₀.cs,Deck.value y (priceAt V f k)=v₁.q k) :
    Home y n R V v₁ f past := by
  have mem : ∀k∈v₁.cs,k∈v₀.cs:=by rw [e.order];exact fun _ p=>p
  refine ⟨by rw [e.order];exact h.distinct,by rw [e.order];exact h.short,
    fun j m=>h.inside j (mem j m),
    fun j m i l=>h.unique j (mem j m) i (mem i l),?_,?_⟩
  · intro k m
    have mk:=mem k m
    obtain ⟨lo,hi,u,top⟩:=h.interval mk
    have s₁:=h.data k mk
    have lk:=(e.old _ mk).1
    have set:=(e.old _ mk).2
    refine ⟨?_,?_,(same _ (by omega) (by omega)).trans s₁.name,
      (same _ (by omega) (by omega)).trans s₁.mask,
      (same _ (by omega) (by omega)).trans s₁.history,?_,?_,?_,fees _ mk,?_⟩
    · rw [lk];exact (same _ (by omega) (by omega)).trans s₁.first
    · rw [lk];exact (same _ (by omega) (by omega)).trans s₁.second
    · rw [lk];exact (same _ (by omega) (by omega)).trans s₁.vertex
    · rw [lk];exact (same _ (by omega) (by omega)).trans s₁.left
    · rw [lk];exact (same _ (by omega) (by omega)).trans s₁.right
    intro i l
    rw [set];exact (same _ (by omega) (by omega)).trans (s₁.bits _ l)
  rw [e.order]
  intro i hi
  have m:=List.mem_reverse.mp (List.getElem_mem hi)
  have s':=h.address i hi
  have eq:=(e.old _ m).1
  have l:=h.short
  have p:=hi
  rw [List.length_reverse] at p
  have g (j : Nat) (t : j<4) :=same (links V (physical n) i+j) (by unfold links;omega)
    (by unfold links;omega)
  refine ⟨(g 0 (by decide)).trans s'.price,?_,?_⟩
  · rw [eq];exact (g 2 (by decide)).trans s'.left
  rw [eq];exact (g 3 (by decide)).trans s'.right

theorem Retained.slotted (e : Retained v₀ v₁) (sl : Rise.Slotted n v₀ f) :
    Rise.Slotted n v₁ f := by
  intro i m
  rw [e.order] at m
  rw [(e.old _ m).1]
  exact sl _ m

#print axioms charged
#print axioms Retained.slotted

end Repair

end Files
end Yard
end Trim
end PortGauge
