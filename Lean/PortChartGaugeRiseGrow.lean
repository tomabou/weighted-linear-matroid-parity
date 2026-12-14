import PortChartGaugeRiseKeep

/-! Extend the injective, address-stable cut file after one physical issuance. No older key or chronological identifier is renumbered. -/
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

def Slotted (n : Nat) (w : Books P) (f : Nat→Nat) :=
  ∀i∈w.cs,2*f i<physical n ∨ ∃k, f i=physicalAt n k ∧
    ((w.link i).1=2*k ∨ (w.link i).1=2*k+1)

theorem Slotted.start (small : 2*v₀.cs.length≤physical n) (nd : v₀.cs.reverse.Nodup) :
    Slotted n v₀ (rank v₀) := by
  intro i m
  obtain ⟨j,g,rfl⟩:=List.mem_iff_getElem.mp (List.mem_reverse.mpr m)
  left;rw [rank_index nd g]
  rw [List.length_reverse] at g
  omega

theorem Slotted.unused (a : Slotted n v₀ f) (pair : 2*k+1<physical n)
    (free : ∀i∈v₀.cs,(v₀.link i).1≠2*k ∧ (v₀.link i).1≠2*k+1) :
    ∀i∈v₀.cs,f i≠physicalAt n k := by
  intro i m eq
  have z:=free _ m
  rcases a _ m with l|⟨j,h,b⟩
  · unfold physicalAt PortSeat.ownerIndex at eq;omega
  unfold physicalAt PortSeat.ownerIndex at eq h
  omega

theorem Slotted.next (a : Slotted n v₀ f)
    (grow : Added v₀ v₁ j) (link : (v₁.link j).1=2*k ∨ (v₁.link j).1=2*k+1) :
    Slotted n v₁ (assign f j (physicalAt n k)) := by
  intro i m
  rw [grow.slots,List.mem_cons] at m
  rcases m with rfl|m
  · right;exact ⟨k,ite_eq_left rfl,link⟩
  rw [assign,ite_eq_right (grow.different m),(grow.old _ m).1]
  exact a _ m

theorem distinct (h : Home x n R V v₀ f past)
    (a : Added v₀ v₁ j) (free : ∀i∈v₀.cs,f i≠physicalAt n k) :
    ∀i∈v₁.cs,∀m∈v₁.cs,assign f j (physicalAt n k) i=assign f j (physicalAt n k) m→i=m := by
  intro i e t m eq
  rw [a.slots,List.mem_cons] at e m
  rcases e with rfl|e <;>rcases m with rfl|m
  · rfl
  · rw [assign,ite_eq_left rfl,assign,ite_eq_right (a.different m)] at eq
    exact False.elim (free _ m eq.symm)
  · rw [assign,ite_eq_right (a.different e),assign,ite_eq_left rfl] at eq
    exact False.elim (free _ e eq)
  rw [assign,ite_eq_right (a.different e),assign,ite_eq_right (a.different m)] at eq
  exact h.unique _ e _ m eq

theorem growHome (b : Entered x y n R V v₀.cs.length j k v₁)
    (s : Space R V T (physical n) v₀.cs.length) (old : Home x n R V v₀ f past)
    (a : Added v₀ v₁ j) (short : v₀.cs.length<physical n)
    (free : ∀i∈v₀.cs,f i≠physicalAt n k) :
    Home y n R V v₁ (assign f j (physicalAt n k)) (assign past j j) := by
  have h:=keepHome b s old free
  refine ⟨?_,by rw [a.slots,List.length_cons];omega,?_,distinct h a free,?_,?_⟩
  · rw [(List.reverse_perm _).nodup_iff,a.slots,List.nodup_cons]
    exact ⟨a.free,(List.reverse_perm _).nodup_iff.mp h.distinct⟩
  · intro i m
    rw [a.slots,List.mem_cons] at m
    rcases m with rfl|m
    · rw [assign,ite_eq_left rfl]
      unfold physicalAt PortSeat.ownerIndex;omega
    rw [assign,ite_eq_right (a.different m)]
    exact h.inside _ m
  · intro i m
    rw [a.slots,List.mem_cons] at m
    unfold priceAt
    rcases m with rfl|m
    · simp only [assign];exact b.saved
    simp only [assign,ite_eq_right (a.different m)]
    exact a.saved m (h.data _ m)
  intro i g
  have perm : v₁.cs.reverse=v₀.cs.reverse++[j]:=by rw [a.slots,List.reverse_cons]
  by_cases l:i<v₀.cs.reverse.length
  · have eq : v₁.cs.reverse[i]=v₀.cs.reverse[i]:=by simp only [perm,List.getElem_append_left l]
    have m:=List.mem_reverse.mp (List.getElem_mem l)
    rw [eq,priceAt,assign,ite_eq_right (a.different m)]
    exact a.bind m (h.address i l)
  have endAt : i=v₀.cs.length :=by
    rw [perm,List.length_append,List.length_singleton] at g
    rw [List.length_reverse] at g l
    omega
  have eq : v₁.cs.reverse[i]=j:=by
    simp only [perm,List.getElem_append_right (Nat.le_of_not_lt l)]
    simp
  rw [eq,priceAt,assign,ite_eq_left rfl,endAt]
  exact b.bind

#print axioms growHome
#print axioms Slotted.next

end Rise

end Repair

end Files
end Yard
end Trim
end PortGauge
