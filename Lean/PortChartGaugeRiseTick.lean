import PortChartGaugeRiseBump

/-! Linear-time exact q update alongside an already executed uncapped height tick. No logical repaint or second half-step. -/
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

open PortSignedCap (Want Written priceDeck priceDeckRun)
open PortChart.Exit (Network Ports)
open PortStrips (Parked InPark)
variable {δ : Lex P}

theorem Ready.adjusted (a : Ready t u R x s rr v₀ (d₁.bump δ) ms f past)
    (b : Stage x u.n R (vault u.n R) v₀ (d₁.bump δ) ms f past)
    (wide : 128≤header t)
    (w₁ : Written x y v₀ d₁ ms δ (priceAt (vault u.n R) f) v₀.cs.reverse) :
    Ready t u R y s rr (v₀.tick d₁ ms δ) (d₁.bump δ) ms f past := by
  have keep (i : Nat) (e : i<75 ∨ 86<i) := w₁.indices i (by omega) (by omega)
  have pos:=b.space.nonzero
  have hi:=b.space.upper
  have g:=PortFreshBank.before t u
  have h:=a.plan.arena.above
  unfold PortFreshBank.top at h
  have r : Plan t u R y rr (d₁.bump δ):=by
    apply a.plan.relocated
    · intro i e;exact keep i (by omega)
    intro i e
    have bound:=a.plan.bound _ e
    have w : positions t u≤R:=by omega
    change queueBase t u+2*physical u.n≤R at w
    have j:=a.plan.prices _ e
    unfold PortDeadlineMerge.key
    rw [highValue b w₁ _ (by unfold PortLaunch.Records.ptr;omega),
      highValue b w₁ _ (by unfold PortLaunch.Records.ptr;omega)]
    exact j
  have c : Live t u s y:=by
    have ar:=a.plan.arena.safe
    have b:=fence R (n:=u.n) (by unfold physical at pos;omega)
    unfold endBox at b
    refine StencilPivotWindow.keep a.live ?_ (fun i _=>congrFun w₁.field i)
    intro i e
    change i<7 ∨ i=9 ∨ header t≤i ∧ i<key t u.n ∨ x.index (header t+1)≤i at e
    exact keep i (by omega)
  have tags : Tagged (PortScanArena.mark u.n R) (physical u.n) y ms:=by
    intro i l
    exact (keep _ (by unfold PortArm.Donor.bank PortScanArena.mark;omega)).trans (a.tags i l)
  refine a.updated ?_ r c tags ⟨rfl,fun _ _=>⟨rfl,rfl⟩⟩
    (fun _ h=>w₁.vals _ (List.mem_reverse.mpr h))
  intro i e
  unfold InPark at e
  exact keep i (by omega)

theorem Ready.advanceOnly (a : Ready t u R x s rr v₀ (d₁.bump δ) ms f past)
    (sc : Scalars P) (wide : 128≤header t)
    (net : Network u d₁ ms v₀) (ports : Ports d₁ ms v₀)
    (date : PortDeadlineMerge.key x 10=δ) :
    ∃ y,Runs sc u (Repair.advanceOnly t) x y (1740*physical u.n) ∧
      Ready t u R y s rr (v₀.tick d₁ ms δ) (d₁.bump δ) ms f past ∧
      Accounted x y u.n R v₀.cs.length := by
  obtain ⟨z,c,g,b,p⟩:=a.rearm sc wide
  have atz : PortDeadlineMerge.key z 10=δ:=by
    unfold PortDeadlineMerge.key;rw [g.val];exact date
  obtain ⟨y,h,e⟩:=priceDeckRun (sc:=sc) (due b atz) net ports
  refine ⟨y,(c.seq h).mono ?_,p.adjusted b wide e,accounted b g e⟩
  have bound:=b.space.length
  have pos:=b.space.nonzero
  rw [List.length_reverse]
  unfold rearmFee;omega

#print axioms Ready.adjusted
#print axioms Ready.advanceOnly

end Repair

end Files
end Yard
end Trim
end PortGauge
