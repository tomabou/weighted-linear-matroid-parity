import PortChartGaugeYardLedger
import PortSignedCapActual

/-! Reading the signed-cap ABI. The only extra per-slot data are the two labels and raw-mask pointer/content in index memory. Price and key come directly from the existing cap invariant. -/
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

variable {slot : Nat→Nat}

structure Caps (x : Ctrl F P) (w : Books P) (slot : Nat→Nat) (T N n : Nat) : Prop where
  limit : x.index 88≤T
  space : ∀k∈w.cs,slot k+4≤T
  first : ∀k∈w.cs,x.index (slot k)=(w.link k).1
  second : ∀k∈w.cs,x.index (slot k+1)=(w.link k).2
  bits : ∀k∈w.cs,49≤x.index (slot k+3) ∧ x.index (slot k+3)+N≤T ∧
    ∀i<N,x.index (x.index (slot k+3)+i)=(w.sets k i).toNat
  valid : ∀k∈w.cs,k+n<N/2

theorem itemsOfReads (base : 49≤H₀)
    (data : ∀ i (l : i<ks.length),∃Q M,Source x w₀ T N n (H₀+4*i) ks[i] Q M) :
    Items x w₀ T N n H₀ ks := by
  induction ks generalizing H₀ with
  | nil=>trivial
  | cons k ks ih=>
    refine ⟨?_,ih (by omega) ?_⟩
    · exact data 0 (by simp)
    intro i l
    have e:=data (i+1) (by simpa using l)
    rw [show H₀+4*(i+1)=H₀+4+4*i by omega] at e
    exact e

theorem itemsOfPack
    (pack : PortSignedCap.Pack x h.ledger h.front.desk h.front.mark u.n R slot)
    (ext : Caps x h.ledger slot T N n) :
    Items x h.ledger T N n (x.index 86) h.ledger.cs.reverse := by
  have lo:=pack.deck.p
  have hi:=ext.limit
  rw [pack.deck.finish] at hi
  apply itemsOfReads (by omega)
  intro i l
  let k:=h.ledger.cs.reverse[i]
  have m : k∈h.ledger.cs := List.mem_reverse.mp (List.getElem_mem l)
  obtain ⟨a,d,e,_⟩:=pack.slots k m
  obtain ⟨j,b,f⟩:=ext.bits k m
  exact ⟨slot k,x.index (slot k+3),by omega,by omega,
    (pack.deck.raw i l).price,by omega,ext.space k m,ext.first k m,ext.second k m,e,rfl,j,b,f,d,ext.valid k m⟩

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
    {sc : Scalars P}


theorem archiveOrder (ok : h.Contact sc u) (perm : ys.Perm (h.board.X++h.board.Y)) :
    h.ledger.cs.reverse.filter (take false h.ledger ys)=h.board.old ∧
    h.ledger.cs.reverse.filter (take true h.ledger ys)=h.board.new ∧
    (h.board.old++h.board.new).Perm h.ledger.cs := by
  have e:=perm.trans ok.exact.2.2.1.symm
  refine ⟨?_,?_,ok.annotation.all⟩
  · change _=h.ledger.retained h.walk
    apply List.filter_congr
    intro k _
    simp only [take,Bool.false_eq_true,↓reduceIte,e.mem_iff]
  change _=h.ledger.replacements h.walk
  apply List.filter_congr
  intro k m
  have ne : h.ledger.q k≠0:=fun e=>(ok.paid k (List.mem_reverse.mp m)).2 (by rw [e];exact Std.le_refl _)
  simp [take,e.mem_iff,ne]

#print axioms itemsOfPack
#print axioms archiveOrder

end Ink

end Yard
end Trim
end PortGauge
