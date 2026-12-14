import PortChartGaugeRiseWrite

/-! A single upper-half slot is allocated per new pair, independently of its logical cut key. Earlier prices and full support masks are read back unchanged. -/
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

open PortSeat (ownerIndex)

def assign (f : Nat→Nat) (k e i : Nat) := if i=k then e else f i
def physicalAt (n k : Nat) := ownerIndex (physical n) k
def fresh (w : Books P) := Desk.spare w.cs

structure Added (a b : Books P) (j : Nat) : Prop where
  slots : b.cs=j::a.cs
  free : j∉a.cs
  old : ∀i∈a.cs,b.link i=a.link i ∧ b.sets i=a.sets i ∧ b.q i=a.q i

theorem Added.different (a : Added v₀ v₁ j) (m : i∈v₀.cs) : i≠j := fun p=>a.free (p ▸ m)

theorem Added.saved (a : Added v₀ v₁ j) (m : i∈v₀.cs)
    (q : Saved x N S M T U v₀ i k) : Saved x N S M T U v₁ i k := by
  have b:=a.old _ m
  refine ⟨?_,?_,q.name,q.mask,q.history,?_,?_,?_,?_,?_⟩
  · rw [b.1];exact q.first
  · rw [b.1];exact q.second
  · rw [b.1];exact q.vertex
  · rw [b.1];exact q.left
  · rw [b.1];exact q.right
  · rw [b.2.2];exact q.fee
  rw [b.2.1];exact q.bits

theorem Added.bind (a : Added v₀ v₁ j) (m : i∈v₀.cs)
    (q : Bind x S F₀ U v₀ i) : Bind x S F₀ U v₁ i := by
  refine ⟨q.price,?_,?_⟩ <;>rw [(a.old _ m).1]
  · exact q.left
  exact q.right

theorem transfer (h : Home x n R V v₀ f past)
    (small : ∀ i,V≤i→i<V+12*physical n→y.index i=x.index i)
    (bits : ∀j∈v₀.cs, ∀i,i<physical n →
      y.index (masks V (physical n) (f j)+i)=x.index (masks V (physical n) (f j)+i))
    (fee : ∀i,V≤i→i<V+8*physical n→y.value i=x.value i) :
    Home y n R V v₀ f past := by
  refine ⟨h.distinct,h.short,h.inside,h.unique,?_,?_⟩
  · intro k m
    obtain ⟨lo,hi,u,_⟩:=h.interval m
    refine (h.data k m).move (fun i l r=>small i (by omega) (by omega)) ?_ ?_
    · intro i l r
      obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le l
      exact bits k m j (by omega)
    rw [Deck.value,Deck.value,fee _ (by omega) (by omega),fee _ (by omega) (by omega)]
  intro i e
  have len:=h.short
  have bound:=e
  rw [List.length_reverse] at bound
  have b:=h.address i e
  have q (j : Nat) (p : j<4) :=
    small (links V (physical n) i+j) (by unfold links;omega) (by unfold links;omega)
  exact ⟨(q 0 (by decide)).trans b.price,(q 2 (by decide)).trans b.left,
    (q 3 (by decide)).trans b.right⟩

theorem keepHome (b : Entered x y n R V v₀.cs.length j k v₁)
    (s : Space R V T (physical n) v₀.cs.length) (h : Home x n R V v₀ f past)
    (free : ∀i∈v₀.cs,f i≠physicalAt n k) : Home y n R V v₀ f past := by
  have hi:=s.upper
  have lo:=s.nonzero
  have m:=s.length
  have slot : ownerIndex (physical n) k<physical n :=by unfold ownerIndex;omega
  refine ⟨h.distinct,h.short,h.inside,h.unique,?_,?_⟩
  · intro t m
    obtain ⟨a,c,r,_⟩:=h.interval m
    have no:=free _ m
    unfold physicalAt at no
    refine (h.data _ m).move ?_ ?_ ?_
    · intro i l h
      unfold priceAt slots at l h a c
      exact b.frame _ (by omega) (by unfold slots;omega) (by unfold links;omega)
    · intro i l h
      exact b.frame _ (by omega) (by unfold slots;omega) (by unfold links;omega)
    have g (i : Nat) (e : i<2) :
        y.value (priceAt V f t+i)=x.value (priceAt V f t+i) :=
      b.val _ (by unfold priceAt slots;omega)
    have main:=g 0 (by decide)
    rw [Nat.add_zero] at main
    rw [Deck.value,Deck.value,main,g 1 (by decide)]
  intro i e
  have bound:=e
  rw [List.length_reverse] at bound
  have card:=h.address i e
  have q (j : Nat) (p : j<4):=
    b.frame (links V (physical n) i+j) (by unfold links;omega)
      (by unfold links slots;omega) (by unfold links;omega)
  exact ⟨(q 0 (by decide)).trans card.price,(q 2 (by decide)).trans card.left,
    (q 3 (by decide)).trans card.right⟩

#print axioms keepHome
#print axioms transfer

end Rise

end Repair

end Files
end Yard
end Trim
end PortGauge
