import PortChartGaugeRiseMotion
import PortShadowAdvance

/-! The real signed motion output restores a ready descriptor file without any initialization or scan. Its q-slot identity and historical labels are unchanged. -/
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

theorem Ready.moved (a : Ready t u R x s rr v₀ d₁ ms f past)
    (b : Stage x u.n R (vault u.n R) v₀ d₁ ms f past)
    (wide : 128≤header t)
    (c : PortShadow.Moved t u x y R rr v₀ d₁ ms δ (priceAt (vault u.n R) f)) :
    Ready t u R y s rr (v₀.tick d₁ ms δ) (d₁.bump δ) ms f past := by
  have pos:=b.space.nonzero
  have hi:=b.space.upper
  have sh:=b.space.length
  have reg:=b.control
  have keep (i : Nat) (lim : i<10 ∨ 88<i)
      (free : i<R+296*physical u.n ∨ R+297*physical u.n<i) :
      y.index i=x.index i := by
    refine c.fixed i ⟨by omega,?_,?_⟩ (by omega)
    · rw [reg.null];unfold zeroCell;omega
    rw [reg.dst,reg.last];unfold out;omega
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
  refine ⟨c.ready,live,tags,⟨(saved _ (by unfold rootCell;omega)).trans a.reg.base,
      (saved _ (by unfold rootCell;omega)).trans a.reg.endAt⟩,
    charged a.bank.toHome ⟨rfl,fun _ _=>⟨rfl,rfl⟩⟩
      (fun i l _=>saved _ (by omega)) c.prices,
    a.bank.space,c.ready.dir,a.bank.link,
    a.bank.keys.move (fun i l _=>saved _ (by unfold mirror at l;omega))⟩

#print axioms Ready.moved

end Repair

end Files
end Yard
end Trim
end PortGauge
