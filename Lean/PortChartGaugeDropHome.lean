import PortChartGaugeDropWrite

/-! Locked survivors keep all physical slot indices, old logical provenance words and charge/mask values. Only the shrinking stream rank changes. -/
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

theorem Cut.small (a : Cut v₀ k ks xs) (h : Home x n R V v₀ f past) :
    ks.length+xs.length<physical n ∧
    (without v₀ k).cs.length=ks.length+xs.length := by
  have e:=congrArg List.length a.old
  have m:=congrArg List.length a.gone
  rw [List.length_reverse,List.length_append,List.length_cons] at e
  rw [List.length_reverse,List.length_append] at m
  have b:=h.short
  exact ⟨by omega,m⟩

theorem Cut.bind (a : Cut v₀ k ks xs) (h : Home x n R V v₀ f past)
    (p : Space R V T (physical n) v₀.cs.length)
    (m : Shrunk x y R V (physical n) ks.length xs.length)
    (b : i<(without v₀ k).cs.reverse.length) :
    Bind y (priceAt V f (without v₀ k).cs.reverse[i]) (links V (physical n) i)
      (PortRole.bank n R) (without v₀ k) (without v₀ k).cs.reverse[i] := by
  have lo:=p.upper
  have pos:=p.nonzero
  by_cases before : i<ks.length
  · obtain ⟨old,eq⟩:=a.before before b
    have g:=h.address i old
    rw [eq] at g
    have same (j : Nat) (e : j<4) :=
      m.keep (links V (physical n) i+j) (by unfold links;omega)
        (by unfold links rootCell;omega) (by unfold links;omega)
    exact ⟨(same 0 (by decide)).trans g.price,(same 2 (by decide)).trans g.left,
           (same 3 (by decide)).trans g.right⟩
  obtain ⟨old,eq⟩:=a.after (by omega) b
  have g:=h.address (i+1) old
  rw [eq] at g
  have small:=b
  rw [a.gone,List.length_append] at small
  have next (j : Nat) (e : j<4) :
      y.index (links V (physical n) i+j)=x.index (links V (physical n) (i+1)+j) := by
    have r:=m.row (4*(i-ks.length)+j) (by omega)
    unfold links
    rw [show V+8*physical n+4*i+j=V+8*physical n+4*ks.length+(4*(i-ks.length)+j) by omega,
      r,show V+8*physical n+4*ks.length+(4*(i-ks.length)+j)+4=
        V+8*physical n+4*(i+1)+j by omega]
  exact ⟨(next 0 (by decide)).trans g.price,(next 2 (by decide)).trans g.left,
          (next 3 (by decide)).trans g.right⟩

theorem Cut.home (a : Cut v₀ k ks xs) (h : Home x n R V v₀ f past)
    (p : Space R V T (physical n) v₀.cs.length)
    (m : Shrunk x y R V (physical n) ks.length xs.length) :
    Home y n R V (without v₀ k) f past := by
  have eq:=a.small h
  have mem : ∀j∈(without v₀ k).cs,j∈v₀.cs:=fun _ l=>List.mem_of_mem_erase l
  refine ⟨?_,by omega,fun j hj=>h.inside _ (mem j hj),
    fun i mi j mj=>h.unique _ (mem i mi) _ (mem j mj),?_,fun _ e=>a.bind h p m e⟩
  · rw [(List.reverse_perm _).nodup_iff]
    exact List.Nodup.erase _ ((List.reverse_perm _).nodup_iff.mp h.distinct)
  intro j e
  have v:=mem _ e
  have s:=h.data _ v
  obtain ⟨l₁,h₁,l₂,_⟩:=h.interval v
  have pos:=p.nonzero
  have hi:=p.upper
  have q:=s.move (y:=y)
    (fun _ l u=>m.keep _ (by omega) (by unfold rootCell;omega) (by omega))
    (fun _ l _=>m.keep _ (by omega) (by unfold rootCell;omega) (by omega))
    (by unfold Deck.value;rw [m.val])
  exact ⟨q.first,q.second,q.name,q.mask,q.history,q.vertex,q.left,q.right,q.fee,q.bits⟩

theorem survive (sl : Rise.Slotted n v₀ f) (k : Nat) :
    Rise.Slotted n (without v₀ k) f := fun _ m=>sl _ (List.mem_of_mem_erase m)

#print axioms Cut.home
#print axioms survive
end Remove

end Repair

end Files
end Yard
end Trim
end PortGauge
