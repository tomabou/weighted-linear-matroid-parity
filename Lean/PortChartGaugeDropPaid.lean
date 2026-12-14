import PortChartGaugeDropHome
import PortChartGaugeRiseShadow

/-! Literal cap retirement after a verified shift. The temporary desk here is pre-split; this theorem only removes the expired cut record, not the matrix row and column. -/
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

theorem receipt (q : Cut v₀ k ks xs)
    (s : Space R V T (physical n) v₀.cs.length)
    (r : Registry x (physical n) R V v₀.cs.length)
    (a : Home x n R V v₀ f past) (m : Mirror x (physical n) U V ms)
    (e : Shrunk x y R V (physical n) ks.length xs.length) :
    Safe x y R V (physical n) ∧
    Registry y (physical n) R V (without v₀ k).cs.length ∧
    Home y n R V (without v₀ k) f past ∧ Mirror y (physical n) U V ms := by
  obtain ⟨h,l⟩:=q.small a
  have lo:=s.nonzero
  have hi:=s.upper
  refine ⟨e.safe lo h,⟨?_,?_⟩,q.home a s e,m.move ?_⟩
  · exact (e.keep _ (by unfold rootCell;omega) (by omega) (by unfold rootCell;omega)).trans r.base
  · rw [e.endAt,l];omega
  intro i low _
  unfold mirror at low
  exact e.keep _ (by omega) (by unfold rootCell;omega) (by omega)

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
    {sc : Scalars P}

variable {δ : Lex P}

theorem delete (a : Ready t u R x s rr v₀ d₁ ms f past)
    (sc : Scalars P) (mk : k∈v₀.cs)
    (point : x.index (zeroCell R (physical u.n))=priceAt (vault u.n R) f k) :
    ∃y,Runs sc u (cmd t) x y (1100*physical u.n) ∧
      Safe x y R (vault u.n R) (physical u.n) ∧
      Ready t u R y s rr (without v₀ k) d₁ ms f past ∧
      y.value=x.value := by
  obtain ⟨u₁,u₂,q⟩:=cut a.bank.distinct mk
  obtain ⟨y,r,e⟩:=run sc a.plan.space a.plan.arena a.plan.size a.reg a.bank.space
    a.bank.toHome point q
  obtain ⟨g,b,h,m⟩:=receipt q a.bank.space a.reg a.bank.toHome a.bank.keys e
  have p:=g.plan a.bank.space a.plan
  have hn:=Nat.lt_of_lt_of_le p.space.legal.1 p.space.legal.2
  refine ⟨y,r,g,⟨p,g.live a.bank.space a.plan.arena a.live,g.tags a.bank.space a.tags,b,
    h,space hn h.short R,p.dir,?_,m⟩,e.val⟩
  exact fun _ j=>a.bank.link _ (List.mem_of_mem_erase j)

theorem dropped (a : Ready t u R x s rr v₀ d₁ ms f past)
    (b : Stage x u.n R (vault u.n R) v₀ d₁ ms f past)
    (sc : Scalars P) (wide : 128≤header t)
    (c : PortShadow.Moved t u x y R rr v₀ d₁ ms δ (priceAt (vault u.n R) f))
    (w₁ : v₀.winner d₁ ms=some k) :
    ∃z,Runs sc u (cmd t) y z (1100*physical u.n) ∧
      Safe y z R (vault u.n R) (physical u.n) ∧
      Ready t u R z s rr (without (v₀.tick d₁ ms δ) k) (d₁.bump δ) ms f past ∧
      z.value=y.value := by
  have pt:=(c.pointer _ w₁).1
  rw [b.control.null] at pt
  exact delete (a.moved b wide c) sc (Books.won w₁).1 pt

#print axioms delete
#print axioms dropped
end Remove

end Repair

end Files
end Yard
end Trim
end PortGauge
