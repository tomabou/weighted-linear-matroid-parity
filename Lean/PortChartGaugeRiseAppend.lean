import PortChartGaugeRiseIssue

/-! Full physical append from a new roster, verified stripe, and surviving file. No quadratic header reconstruction is used at a birth. -/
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

def nextSlot (n k : Nat) (w : Books P) (f : Nat→Nat) :=
  assign f (fresh w) (physicalAt n k)
def history (w : Books P) (past : Nat→Nat) := assign past (fresh w) (fresh w)
set_option linter.unusedSectionVars false

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
    {sc : Scalars P}

theorem appendRun (sc : Scalars P) (p : Plan t u R x rr d₁)
    (live : Live t u s x)
    (tags : Tagged (PortScanArena.mark u.n R) (physical u.n) x ms₁)
    (reg : Registry x (physical u.n) R (vault u.n R) v₀.cs.length)
    (h : Home x u.n R (vault u.n R) v₀ f past)
    (mirror : Mirror x (physical u.n) (PortRole.bank u.n R) (vault u.n R) ms)
    (point : Locator x u.n R) (tip : 2*k+1<physical u.n)
    (stored : x.index (R+55*physical u.n)=2*k)
    (link : v₁.link (fresh v₀)=orient (rr (2*k)) k)
    (short : v₀.cs.length<physical u.n) (zero : v₁.q (fresh v₀)=0)
    (bits : ∀i<physical u.n,x.index (freshMask u.n R k+i)=(v₁.sets (fresh v₀) i).toNat)
    (added : Added v₀ v₁ (fresh v₀))
    (free : ∀i∈v₀.cs,f i≠physicalAt u.n k)
    (bounds : ∀i∈v₀.cs,(v₀.link i).1<physical u.n)
    (up : Updates (physical u.n) k ms ms₁) :
    ∃y,Runs sc u (cmd t) x y (4000*physical u.n) ∧
      Safe x y R (vault u.n R) (physical u.n) ∧
      Ready t u R y s rr v₁ d₁ ms₁ (nextSlot u.n k v₀ f) (history v₀ past) := by
  have hn:=Nat.lt_of_lt_of_le p.space.legal.1 p.space.legal.2
  have sp:=space hn h.short R
  have pos:=sp.nonzero
  obtain ⟨v,a,e⟩:=openCardRun sc p reg h point tip stored link short zero bits
  have keep:=e.safe sp short
  have p₁:=keep.plan sp p
  have tags₁:=keep.tags sp tags
  have eq : v₁.cs.length=v₀.cs.length+1:=by rw [added.slots,List.length_cons]
  have sp':=space hn (show v₁.cs.length≤physical u.n by omega) R
  have old:=e.registry sp reg
  have saved:=e.mirrorOld sp short mirror
  have st : v.index (R+55*physical u.n)=2*k:=(keep.low sp _ (by omega) (by omega)).trans stored
  obtain ⟨y,b,w,z,l⟩:=rescanRun sc p₁.space p₁.arena p₁.size old 1 st tip saved tags₁ up short
  rw [←eq] at z
  have kept:=keep.trans (w.safe sp')
  have now:=kept.plan sp p
  have valid : Home v u.n R (vault u.n R) v₁ (nextSlot u.n k v₀ f) (history v₀ past) :=
    growHome e sp h added short free
  refine ⟨y,(a.seq b).mono (costed pos),kept,now,kept.live sp p.arena live,kept.tags sp tags,z,
    w.home sp' valid,sp',now.dir,?_,l⟩
  intro i m
  rw [added.slots,List.mem_cons] at m
  rcases m with rfl|m
  · rw [link,orient];split <;>dsimp <;>omega
  rw [(added.old _ m).1]
  exact bounds _ m

#print axioms appendRun

end Rise

end Repair

end Files
end Yard
end Trim
end PortGauge
