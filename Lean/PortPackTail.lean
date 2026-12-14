import PortPackFinished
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
set_option linter.unusedSectionVars false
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

open Form (Booklet Compiled)
open PortChart.Exit.Reopen.Gauge
open Device (RawBoard start Scene)
open Deck (Guard)
variable {routes : Nat→List Nat} {c₀ : Nat}

open PortReplayAt (Installed invoke)
open PortDispatchLedger (body)
open PortController (step)
open PortRosterPath (Linked)
open PortTwin.Masks (Feed boundary cutIn)
open PortCopyWalk (make finalBook Complete)
open PortTrace (Schedule)
open PortWalkPath (Prepared)
open PortBill (lines)
open BoardCalendar (Log)
variable {ret reject root : Nat} {front back pre more : Program}
    {q₀ : Log F P} {pool : List Nat}

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
    {sc : Scalars P}


open PortScanArena (Arena)
open PortTwin.Masks (Crossing)
variable {storage : Nat→Nat→List Nat} {start₀ : Ctrl F P}


def packTail (a : Recipe .rect (2*l) (4*l+1)) :=
  (replayRecorded a ;;ₚ PortShadow.dual a.tab) ;;ₚ Pack.cmd a.tab

def packFee (a : Recipe .rect (2*l) (4*l+1)) (n c deg : Nat) :=
  passFee a n c deg+allowance n+(118*physical n+43)+Pack.fee a.tab n

theorem packedRun (a : Recipe .rect (2*l) (4*l+1)) (hc : Device.quota a≤c₀) (deg : Nat)
    (legal : u.Legal) (ok : h.Contact sc u) (renew : h.Renewal sc u routes storage)
    (q : Complete a.tab u d₀ (initialLabels u h.board.B) v s x r₀ h p₀.A p₀.J s₂ j xs₀ resume y)
    (p : Resident a.tab u h.board p₀ y) (linked : Backup.Linked (physical u.n) p₀ y h.board)
    (shadow : Shadow y p₀ h)
    (region : Yard.Fenced a.tab u R h.board p₀) (ar : Arena a.tab u R start₀)
    (log : start₀.index (control a.tab u.n+17)=p₀.A) (before : Crossing a.tab u p₀ start₀ y)
    (recording : Recording a sc u h p₀ routes c₀ deg) :
    y.pc=resume ∧ ∃ z, Runs sc u (packTail a) y z (packFee a u.n c₀ deg) ∧
      Pack.Finished sc a.tab u d₀ R h p₀ routes storage start₀ z := by
  have p₁:=before.arena legal renew.restart.present.even region ar
  have ptr:=(Pack.preserved legal region before log).1
  obtain ⟨pc,v₁,s₃,r₁,m,layer,logged,hold⟩ :=
    closeRecorded a hc deg legal ok routes q p linked region.backup shadow region p₁ ptr recording
  obtain ⟨v₂,r₂,d,labels,carry⟩:=Pack.preservedDual (sc:=sc) legal region m layer logged
  obtain ⟨z,r₃,o⟩:=Pack.dualRun legal renew.restart d region
  exact ⟨pc,z,(r₁.seq r₂).seq r₃,Pack.done legal renew region ar log
    (before.post (hold.thenStep carry)) d labels o⟩

#print axioms packedRun
end Trim
end PortGauge
