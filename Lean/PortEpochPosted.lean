import PortEpochSetupPC
import PortPackDispatch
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
open PortCopyWalk (make finalBook EpochComplete)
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


def postedEntry (a : Recipe .rect (2*l) (4*l+1)) (pre : Program) (resume : Nat) :=
  PortReplayAt.place (replayRecorded a ;;ₚ PortShadow.dual a.tab) pre resume

def PostedSite (a : Recipe .rect (2*l) (4*l+1)) (ret : Nat) (front back : Program)
    (reject resume : Nat) (pre more : Program) :=
  Linked a ret front back reject (addr pre)
    (PortCopyWalk.after (make a) (boundary a.tab (postedEntry a pre resume))) more

theorem postedSite (a : Recipe .rect (2*l) (4*l+1)) (ret : Nat) (front gap onset : Program)
    (reject resume : Nat) (more : Program) :
    ∃ tail, PostedSite a ret front (PortRelease.back a ret front gap tail) reject resume
      (PortPeelSite.pre a ret front gap onset) more := by
  let p := PortPeelSite.pre a ret front gap onset
  let extra := (replayRecorded a ;;ₚ PortShadow.dual a.tab).emit (addr p) ++ [Inst.jump resume]
  have eq : PortPeelSite.pre a ret front gap (onset++extra)=postedEntry a p resume := by
    simp only [PortPeelSite.pre,PortChart.commit,postedEntry,PortReplayAt.place,p,extra,List.append_assoc]
  obtain ⟨tail,h⟩ := PortTwin.Masks.site a ret front gap (onset++extra) reject (addr p) more
  rw [eq] at h
  exact ⟨tail,h⟩

theorem PostedSite.returning (link : PostedSite a ret front back reject resume pre more) :
    Installed (body a ret front back) (replayRecorded a ;;ₚ PortShadow.dual a.tab) pre resume := by
  obtain ⟨post,w⟩ := link.site.installed
  unfold Installed
  rw [w]
  simp only [PortReplayAt.place,PortRosterPath.start,PortCopyWalk.after,boundary,cutIn,postedEntry,List.append_assoc]
  exact ⟨_,rfl⟩

theorem postedEpoch (ok : h.Contact sc u) (busy : h.Busy u) (routes : Nat→List Nat)
    (ev : u.m%2=0) {e : PortLedger.Record}
    (ap : PortCopyWalk.Aperture u h) (room : PortCopyWalk.Headroom u v h)
    (prior : PortEpoch.Account u.n v)
    (input : Prepared a.tab u d₀ (initialLabels u h.board.B) v s x r₀ q₀ pool e)
    (desk : q₀.desk=h.front.desk)
    (legal : u.Legal) (hc : minimum a≤c₀) (deg : Nat)
    (link : PostedSite a ret front back reject resume pre more)
    (pc : x.pc=addr (postedEntry a pre resume))
    (free : PortTwin.Vacant (eval s) h.board.newGates) (perm : xs.Perm (h.board.X++h.board.Y))
    (feed : Feed a.tab u h p₀ x xs root) (shadow : Shadow x p₀ h)
    (region : Yard.Fenced a.tab u R h.board p₀) (ar : Arena a.tab u R x)
    (log : x.index (control a.tab u.n+17)=p₀.A) :
    ∃w y s₂ j pairs z s₃ n,
      EpochComplete a.tab u d₀ (initialLabels u h.board.B) v s w (PortRoster.Picks.selected r₀ xs)
        h p₀.A p₀.J s₂ j pairs (addr pre) y ∧
      PortShadow.Dual a.tab u d₀ h p₀ routes z s₃ ∧ Logged h p₀.A z ∧ Crossing a.tab u p₀ x z ∧ z.pc=resume ∧
      Segment (PortController.step (PortDispatchLedger.body a ret front back) sc u) x z n ∧
      n≤dualSupplement a u.n c₀ deg+allowance u.n+PortBill.cost (PortPrefix.diff
        (PortPrefix.spent u.n (finalBook u v s s₂ h j pairs)) (PortPrefix.spent u.n v))
        (PortResidual.tariff a c₀ deg u.n) := by
  have dc : PortCopyWalk.minimum a≤c₀ := Nat.le_trans (Nat.le_max_left _ _) hc
  have dp : Device.quota a≤c₀ := Nat.le_trans (Nat.le_max_right _ _) hc
  obtain ⟨w,y,s₂,j,pairs,n,out,ready,linked,e,firstHold,first,pay⟩ :=
    PortTwin.Masks.crossEpoch ok ap room prior input desk legal dc deg link pc free perm feed
  have sh : Shadow y p₀ h := by
    intro i mi
    rw [Cache.raw,Deck.value,e]
    exact shadow i mi
  have p₁:=firstHold.arena legal ev region ar
  have ptr:=(Pack.preserved legal region firstHold log).1
  obtain ⟨pos,v₁,s₃,r₁,m,layer,logged,hold⟩ :=
    closeEpoch a dp deg legal ok routes out ready linked region.backup sh region p₁ ptr
      (recordingOf legal ok busy routes hc deg)
  obtain ⟨v₂,r₂,d,labels,carry⟩:=Pack.preservedDual (sc:=sc) legal region m layer logged
  have change₀:=firstHold.post (hold.thenStep carry)
  obtain ⟨k,time,cost⟩:=invoke link.returning pos (r₁.seq r₂)
  refine ⟨w,y,s₂,j,pairs,_,s₃,_,out,dualRelocate d resume,labels.keep (fun _ _ _=>rfl),
    ⟨change₀.base,change₀.keep⟩,rfl,PortController.join first time,?_⟩
  unfold dualSupplement
  omega

#print axioms postedSite
#print axioms postedEpoch
end Trim
end PortGauge

