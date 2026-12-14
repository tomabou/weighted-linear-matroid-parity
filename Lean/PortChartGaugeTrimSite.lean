import PortChartGaugeTrimClose

/-! The suffix is positioned ahead of the mask-building entry, without any circular fixup of absolute addresses. The last replay jump reaches the suffix, which returns at the caller's address. -/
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

set_option maxHeartbeats 230000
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

def entry (a : Recipe .rect (2*l) (4*l+1)) (pre : Program) (resume : Nat) :=
  PortReplayAt.place (postCmd a) pre resume

def Site (a : Recipe .rect (2*l) (4*l+1)) (ret : Nat) (front back : Program)
    (reject resume : Nat) (pre more : Program) :=
  Linked a ret front back reject (addr pre)
    (PortCopyWalk.after (make a) (boundary a.tab (entry a pre resume))) more

theorem site (a : Recipe .rect (2*l) (4*l+1)) (ret : Nat) (front gap onset : Program)
    (reject resume : Nat) (more : Program) :
    ∃ tail, Site a ret front (PortRelease.back a ret front gap tail) reject resume
      (PortPeelSite.pre a ret front gap onset) more := by
  let p := PortPeelSite.pre a ret front gap onset
  let extra := (postCmd a).emit (addr p) ++ [Inst.jump resume]
  have eq : PortPeelSite.pre a ret front gap (onset++extra)=entry a p resume := by
    simp only [PortPeelSite.pre,PortChart.commit,entry,PortReplayAt.place,p,extra,List.append_assoc]
  obtain ⟨tail,h⟩ := PortTwin.Masks.site a ret front gap (onset++extra) reject (addr p) more
  rw [eq] at h
  exact ⟨tail,h⟩

theorem Site.returning (link : Site a ret front back reject resume pre more) :
    Installed (body a ret front back) (postCmd a) pre resume := by
  obtain ⟨post,w⟩ := link.site.installed
  unfold Installed
  rw [w]
  simp only [PortReplayAt.place,PortRosterPath.start,PortCopyWalk.after,boundary,cutIn,entry,List.append_assoc]
  exact ⟨_,rfl⟩

#print axioms site
#print axioms Site.returning
end Trim
end PortGauge
