import PortChartGaugeDropShift

/-! Removing a cut only erases its name. The reverse descriptor order after physical compaction is exactly the semantic order. -/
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

namespace Remove
variable {c r₁ e b' at₁ bound delta : Nat}

def without (w : Books P) (k : Nat) : Books P := {w with cs:=w.cs.erase k}

structure Cut (w : Books P) (k : Nat) (ks xs : List Nat) : Prop where
  old : w.cs.reverse=ks++k::xs
  gone : (without w k).cs.reverse=ks++xs
  apart : k∉ks

theorem cut (nd : v₀.cs.reverse.Nodup) (m : k∈v₀.cs) :
    ∃ ks xs,Cut v₀ k ks xs := by
  obtain ⟨ks,xs,l⟩:=List.append_of_mem (List.mem_reverse.mpr m)
  have nil : k∉ks:=by
    intro e
    rw [l] at nd
    exact (List.nodup_append.mp nd).2.2 k e _ List.mem_cons_self rfl
  have old : v₀.cs.Nodup:=(List.reverse_perm _).nodup_iff.mp nd
  refine ⟨ks,xs,l,?_,nil⟩
  change (v₀.cs.erase k).reverse=ks++xs
  rw [old.erase_eq_filter,←List.filter_reverse,←nd.erase_eq_filter,l,List.erase_append_right _ nil,
    List.erase_cons_head]

theorem Cut.exact (a : Cut v₀ k ks xs) :
    ks.length<v₀.cs.reverse.length ∧ ∀h:ks.length<v₀.cs.reverse.length,
      v₀.cs.reverse[ks.length]=k := by
  rw [a.old]
  refine ⟨by simp,?_⟩
  intro h
  rw [List.getElem_append_right (Nat.le_refl _)]
  simp

theorem Cut.before (a : Cut v₀ k ks xs) (p : i<ks.length)
    (b : i<(without v₀ k).cs.reverse.length) :
    ∃ h:i<v₀.cs.reverse.length,v₀.cs.reverse[i]=(without v₀ k).cs.reverse[i] := by
  rw [a.gone] at b
  simp only [a.gone,a.old]
  exact ⟨by rw [List.length_append];omega,
    (List.getElem_append_left p).trans (List.getElem_append_left p).symm⟩

theorem Cut.after (a : Cut v₀ k ks xs) (p : ks.length≤i)
    (b : i<(without v₀ k).cs.reverse.length) :
    ∃ h:i+1<v₀.cs.reverse.length,v₀.cs.reverse[i+1]=(without v₀ k).cs.reverse[i] := by
  have e:=b
  rw [a.gone,List.length_append] at e
  simp only [a.gone,a.old]
  refine ⟨by simp only [List.length_append,List.length_cons] at *;omega,?_⟩
  rw [List.getElem_append_right (by omega),List.getElem_append_right p]
  simp [show i+1-ks.length=i-ks.length+1 by omega]

theorem Cut.spot (a : Cut v₀ k ks xs) (h : Home x n R V v₀ f past) :
    occurs x (V+8*physical n) ks.length (priceAt V f k) := by
  have m : k∈v₀.cs:=List.mem_reverse.mp (by rw [a.old];simp)
  constructor
  · exact (h.address _ a.exact.1).price.trans (congrArg (priceAt V f) (a.exact.2 _))
  intro i hi
  have l : i<v₀.cs.reverse.length:=Nat.lt_trans hi a.exact.1
  have mem:=List.mem_reverse.mp (List.getElem_mem l)
  have sub : v₀.cs.reverse[i]∈ks:=by
    simp only [a.old]
    rw [List.getElem_append_left hi]
    exact List.getElem_mem _
  intro eq
  have e:=(h.address i l).price.symm.trans eq
  unfold priceAt slots at e
  have g:=h.unique _ mem _ m (by omega)
  exact a.apart (g ▸ sub)

#print axioms cut
#print axioms Cut.spot
#print axioms Cut.after
end Remove

end Repair

end Files
end Yard
end Trim
end PortGauge
