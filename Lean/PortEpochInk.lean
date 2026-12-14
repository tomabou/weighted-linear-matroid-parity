import PortEpochDual
import PortChartGaugeYardExecute
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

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
open PortCopyWalk (make finalBook EpochComplete)
open PortTrace (Schedule)
open PortWalkPath (Prepared)
open PortBill (lines)
open BoardCalendar (Log)
open PortReplayAt (place Installed)
variable {ret reject root c₀ : Nat} {front back onset more : Program}
    {q₀ : Log F P} {pool : List Nat} {e : PortLedger.Record}


variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
    {sc : Scalars P}


theorem executeEpoch (ok : h.Contact sc u) (busy : h.Busy u) (routes : Nat→List Nat)
    (ap : PortCopyWalk.Aperture u h) (room : PortCopyWalk.Headroom u v h)
    (prior : PortEpoch.Account u.n v)
    (input : Prepared a.tab u d₀ (initialLabels u h.board.B) v s x r₀ q₀ pool e)
    (desk : q₀.desk=h.front.desk)
    (legal : u.Legal) (hc : minimum a≤c₀) (deg : Nat)
    (link : Site a copy ret front back reject resume onset more)
    (pc : x.pc=addr onset)
    (free : PortTwin.Vacant (eval s) h.board.newGates) (perm : xs.Perm (h.board.X++h.board.Y))
    (ar : Arena a.tab u R x) (base : control a.tab u.n+17≤R)
    (rec : Dossier copy a.tab u h R x xs) (shadow : Shadow x (allocate a.tab u R h.board) h) :
    let p:=allocate a.tab u R h.board
    ∃w y s₂ j pairs z s₃ n,
      EpochComplete a.tab u d₀ (initialLabels u h.board.B) v s w (PortRoster.Picks.selected r₀ xs)
        h p.A p.J s₂ j pairs (addr (opening a copy onset resume)) y ∧
      PortShadow.Dual a.tab u d₀ h p routes z s₃ ∧ z.pc=resume ∧
      Segment (PortController.step (PortDispatchLedger.body a ret front back) sc u) x z n ∧
      n≤supplement a u.n c₀ deg+PortBill.cost (PortPrefix.diff
        (PortPrefix.spent u.n (finalBook u v s s₂ h j pairs)) (PortPrefix.spent u.n v))
        (PortResidual.tariff a c₀ deg u.n) := by
  intro p
  obtain ⟨m,b,done,prepared,old⟩:=opened ok ar input desk perm rec base shadow (bridge a copy onset resume)
  obtain ⟨i,seg,fee⟩:=PortReplayAt.invoke (installed link) pc b
  obtain ⟨w,y,s₂,j,pairs,z,s₃,n,out,post,loc,next,pay⟩:=
    dualEpoch ok busy routes ap room prior prepared desk legal hc deg link
      (entryEq a copy onset resume) free perm done.feed old done.region
  refine ⟨w,y,s₂,j,pairs,z,s₃,_,out,post,loc,PortController.join seg next,?_⟩
  unfold supplement
  omega


#print axioms executeEpoch
end Ink
end Yard
end Trim
end PortGauge

