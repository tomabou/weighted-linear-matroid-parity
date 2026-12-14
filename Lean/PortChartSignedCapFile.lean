import PortChartGaugeRiseTransfer
import PortChartSignedFireSpec

/-! Persistent fields after reading the signed cap. The descriptor
machine uses its own volatile candidate array and spare output word;
the active-slot labels and price-bearing fields stay intact. -/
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

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
    {sc : Scalars P}

variable {δ : Lex P}

structure Seen (x y:Ctrl F P) (R N:Nat) : Prop where
  keep : ∀i,i<10 ∨ 128≤i → i<R+296*N ∨ R+297*N<i → y.index i=x.index i
  vals : ∀i,18≤i → y.value i=x.value i
  field : y.field=x.field
  result : y.result=x.result

theorem Ready.returned (a : Ready t u R x s rr v₀ d₁ ms f past)
    (wide : 128≤header t) (c : Seen x y R (physical u.n)) :
    Ready t u R y s rr v₀ d₁ ms f past := by
  have pos:=a.bank.space.nonzero
  have hi:=a.bank.space.upper
  have keep:=c.keep
  have plan : Plan t u R y rr d₁ := by
    apply a.plan.relocated
    · intro i m;exact keep i (by omega) (by omega)
    intro i m
    have := PortScanArena.order t u
    have := PortScanArena.below t u
    have g := a.plan.prices i m
    unfold PortDeadlineMerge.key
    rw [c.vals _ (by unfold PortLaunch.Records.ptr;omega),
      c.vals _ (by unfold PortLaunch.Records.ptr;omega)]
    exact g
  have fees : ∀k∈v₀.cs,Deck.value y (priceAt (vault u.n R) f k)=v₀.q k := by
    intro k m
    have h:=(a.bank.interval m).1
    rw [←(a.bank.data k m).fee,Deck.value,Deck.value,c.vals _ (by omega),c.vals _ (by omega)]
  have saved (i : Nat) (lo : R+298*physical u.n≤i) :
      y.index i=x.index i:=keep i (by omega) (by omega)
  have live : Live t u s y:=by
    have ar:=a.plan.arena
    have h:=ar.safe
    have m:=ar.above
    have g:=PortScanArena.below t u
    have gap:=gap R (n:=u.n) (by unfold physical at pos;omega)
    have far:=fence R (n:=u.n) (by unfold physical at pos;omega)
    obtain ⟨_,_,far⟩:=far
    unfold endBox at *
    refine StencilPivotWindow.keep a.live ?_ (fun i _=>congrFun c.field i)
    intro i e
    change i<7 ∨ i=9 ∨ header t≤i ∧ i<key t u.n ∨ x.index (header t+1)≤i at e
    change _ ∧ _ ∧ _ ∧ key t u.n≤PortFreshBank.top t u at g
    exact keep i (by omega) (by omega)
  have tags : Tagged (PortScanArena.mark u.n R) (physical u.n) y ms:=by
    intro i l
    exact (keep _ (by unfold PortArm.Donor.bank PortScanArena.mark;omega)
      (by unfold PortArm.Donor.bank PortScanArena.mark;omega)).trans (a.tags i l)
  refine ⟨plan,live,tags,⟨(saved _ (by unfold rootCell;omega)).trans a.reg.base,
      (saved _ (by unfold rootCell;omega)).trans a.reg.endAt⟩,
    charged a.bank.toHome ⟨rfl,fun _ _=>⟨rfl,rfl⟩⟩
      (fun i l _=>saved _ (by omega)) fees,
    a.bank.space,plan.dir,a.bank.link,
    a.bank.keys.move (fun i l _=>saved _ (by unfold mirror at l;omega))⟩


#print axioms Ready.returned
end Repair
end Files
end Yard
end Trim
end PortGauge
