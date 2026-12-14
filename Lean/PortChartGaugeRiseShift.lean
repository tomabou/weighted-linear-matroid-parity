import PortChartGaugeRiseAppend
import PortGrowthFrame

/-! Preservation of cap price, mask, and descriptor banks through an actual birth writer. The touched mask stripe is separated by its stable physical slot. -/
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
open PortSeat (Locator freshMask table)
variable {rr : PortRoster.Roster} {v₁ : Books P} {ms₁ : Nat→Option Nat}
namespace Rise
variable {m r' b k₁ v₁' prim raw p₁ t₀ : Nat} {x₀ : Ctrl F P}

open PortGrowth (Shift place)
open PortSeat (handle headMasks)

theorem shifted (x₁ : Shift x y n R k) (p : 2*k+1<physical n)
    (r : Registry x (physical n) R (vault n R) v₀.cs.length)
    (h : Home x n R (vault n R) v₀ f past)
    (m : Mirror x (physical n) (PortRole.bank n R) (vault n R) ms)
    (free : ∀i∈v₀.cs,f i≠physicalAt n k) :
    Registry y (physical n) R (vault n R) v₀.cs.length ∧
    Home y n R (vault n R) v₀ f past ∧
    Mirror y (physical n) (PortRole.bank n R) (vault n R) ms := by
  obtain ⟨pos,_,lo,_,_,_,l,_,mid,br,_,top⟩:=place R p
  unfold headMasks at l mid
  have word (i : Nat) (a : R+296*physical n≤i) (b : i<vault n R+16*physical n)
      (c : i<vault n R+13*physical n ∨ vault n R+14*physical n≤i) :
      y.index i=x.index i :=
    x₁.same i a (by omega) (by unfold handle;omega) (Or.inl (by omega)) (Or.inl (by omega))
  refine ⟨⟨(word _ (by unfold rootCell;omega) (by unfold rootCell;omega)
    (by unfold rootCell;omega)).trans r.base,
    (word _ (by unfold rootCell;omega) (by unfold rootCell;omega)
    (by unfold rootCell;omega)).trans r.endAt⟩,
    transfer h (fun i b c=>word _ (by omega) (by omega) (by omega)) ?_
      (fun i b _=>x₁.val _ (by omega)),
    m.move (fun i b c=>word _ (by unfold mirror at b;omega) c (Or.inr b))⟩
  intro j tj i hi
  have h₁:=h.inside j tj
  have h₂:=Nat.mul_le_mul_left (physical n) (Nat.succ_le_of_lt h₁)
  rw [Nat.mul_succ] at h₂
  apply x₁.same
  · unfold masks;omega
  · unfold masks;omega
  · unfold masks handle;omega
  · change _ < masks (vault n R) (physical n) (physicalAt n k) ∨
      masks (vault n R) (physical n) (physicalAt n k)+physical n≤_
    rcases Nat.lt_or_gt_of_ne (free _ tj) with e|e
    · have z:=Nat.mul_le_mul_left (physical n) (Nat.succ_le_of_lt e)
      rw [Nat.mul_succ] at z
      left;unfold masks;omega
    have z:=Nat.mul_le_mul_left (physical n) (Nat.succ_le_of_lt e)
    rw [Nat.mul_succ] at z
    right;unfold masks;omega
  left;unfold masks;omega

#print axioms shifted

end Rise

end Repair

end Files
end Yard
end Trim
end PortGauge
