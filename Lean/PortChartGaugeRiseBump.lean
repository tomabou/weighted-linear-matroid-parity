import PortChartGaugeRisePark

/-! The signed q-clock can run after an uncapped PP tick, using the existing half-step in price registers 10/11. The new desk differs from the reference desk only in the endpoint heights. -/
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

def advanceOnly (t : Table) := rearm t ;;ₚ priceDeck

structure Accounted (x y : Ctrl F P) (n R d : Nat) : Prop where
  short : d≤physical n
  ix : ∀i,i<7 ∨ i=9 ∨ 128≤i→i<R+296*physical n ∨ R+312*physical n≤i→
    i<vault n R+8*physical n ∨ vault n R+12*physical n≤i→y.index i=x.index i
  val : ∀i,i<vault n R ∨ vault n R+8*physical n≤i→y.value i=x.value i
  field : y.field=x.field
  res : y.result=x.result

theorem due (a : Stage x n R (vault n R) v₀ (d₁.bump δ) ms f past)
    (day : PortDeadlineMerge.key x 10=δ) :
    Want x v₀ d₁ ms δ n R (priceAt (vault n R) f) v₀.cs.reverse := by
  obtain ⟨p,b⟩:=a.bank
  refine ⟨p.deck.p,p.deck.finish,?_,
    fun i l=>(p.slots i (List.mem_reverse.mp l)).1,
    fun i l=>(p.slots i (List.mem_reverse.mp l)).2.1,
    a.words,day,fun _ h=>List.mem_reverse.mp h,b.prices⟩
  intro i m
  have c:=p.deck.raw i m
  exact ⟨c.low,c.gap,c.price,c.markCell,c.marked,c.left,c.right⟩

theorem highValue (a : Stage x n R (vault n R) v₀ (d₁.bump δ) ms f past)
    (q : Written x y v₀ d₁ ms δ (priceAt (vault n R) f) v₀.cs.reverse)
    (i : Nat) (l : i<vault n R ∨ vault n R+8*physical n≤i) : y.value i=x.value i := by
  apply q.untouched
  intro j m
  have b:=a.interval (List.mem_reverse.mp m)
  unfold exclude;omega

theorem accounted (a : Stage y n R (vault n R) v₀ (d₁.bump δ) ms f past)
    (g : Preserved x y R (vault n R) (physical n) v₀.cs.length)
    (q : Written y z v₀ d₁ ms δ (priceAt (vault n R) f) v₀.cs.reverse) :
    Accounted x z n R v₀.cs.length := by
  have pos:=a.space.nonzero
  have short:=a.space.length
  refine ⟨short,?_,fun i l=>(highValue a q i l).trans (congrFun g.val i),
          q.field.trans g.field,q.result.trans g.res⟩
  intro i lo cap guard
  refine (q.indices _ (by omega) (by omega)).trans (g.keep _ ?_)
  unfold clearOf zeroCell flags
  omega

#print axioms due
#print axioms highValue
#print axioms accounted

end Repair

end Files
end Yard
end Trim
end PortGauge
