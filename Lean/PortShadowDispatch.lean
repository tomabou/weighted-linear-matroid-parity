import PortChartGaugeTrimDispatch
import PortChartGaugeYardPlan
import PortShadowFinish

/-! One controller segment starting before the mask-builder, paying every measured rank edit, pivot, cleanup pass, and deterministic gauge. The precomputed semantic data are used only to specify tape contents and correctness. -/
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

def dualEntry (a : Recipe .rect (2*l) (4*l+1)) (pre : Program) (resume : Nat) :=
  PortReplayAt.place (postCmd a ;;ₚ PortShadow.dual a.tab) pre resume

def DualSite (a : Recipe .rect (2*l) (4*l+1)) (ret : Nat) (front back : Program)
    (reject resume : Nat) (pre more : Program) :=
  Linked a ret front back reject (addr pre)
    (PortCopyWalk.after (make a) (boundary a.tab (dualEntry a pre resume))) more

theorem dualSite (a : Recipe .rect (2*l) (4*l+1)) (ret : Nat) (front gap onset : Program)
    (reject resume : Nat) (more : Program) :
    ∃ tail, DualSite a ret front (PortRelease.back a ret front gap tail) reject resume
      (PortPeelSite.pre a ret front gap onset) more := by
  let p := PortPeelSite.pre a ret front gap onset
  let extra := (postCmd a ;;ₚ PortShadow.dual a.tab).emit (addr p) ++ [Inst.jump resume]
  have eq : PortPeelSite.pre a ret front gap (onset++extra)=dualEntry a p resume := by
    simp only [PortPeelSite.pre,PortChart.commit,dualEntry,PortReplayAt.place,p,extra,List.append_assoc]
  obtain ⟨tail,h⟩ := PortTwin.Masks.site a ret front gap (onset++extra) reject (addr p) more
  rw [eq] at h
  exact ⟨tail,h⟩

theorem DualSite.returning (link : DualSite a ret front back reject resume pre more) :
    Installed (body a ret front back) (postCmd a ;;ₚ PortShadow.dual a.tab) pre resume := by
  obtain ⟨post,w⟩ := link.site.installed
  unfold Installed
  rw [w]
  simp only [PortReplayAt.place,PortRosterPath.start,PortCopyWalk.after,boundary,cutIn,dualEntry,List.append_assoc]
  exact ⟨_,rfl⟩

def dualSupplement (a : Recipe .rect (2*l) (4*l+1)) (n c deg : Nat) :=
  PortTwin.Masks.ceiling n+1+(passFee a n c deg+(118*physical n+43))

theorem dualExecute (ok : h.Contact sc u) (busy : h.Busy u) (routes : Nat→List Nat)
    (sched : Schedule (lines u.m u.n) (physical u.n) v.log)
    (input : Prepared a.tab u d₀ (initialLabels u h.board.B) v s x r₀ q₀ pool sched.record)
    (desk : q₀.desk=h.front.desk)
    (none : sched.record.inside=[]) (empty : PortLedger.cuts sched.record.start=[])
    (unused : sched.exchange.rows.length=0)
    (legal : u.Legal) (hc : minimum a≤c₀) (deg : Nat)
    (link : DualSite a ret front back reject resume pre more)
    (pc : x.pc=addr (dualEntry a pre resume))
    (free : PortTwin.Vacant (eval s) h.board.newGates) (perm : xs.Perm (h.board.X++h.board.Y))
    (feed : Feed a.tab u h p₀ x xs root) (shadow : Shadow x p₀ h)
    (region : Yard.Fenced a.tab u R h.board p₀) :
    ∃w y s₂ j pairs z s₃ n,
      Complete a.tab u d₀ (initialLabels u h.board.B) v s w (PortRoster.Picks.selected r₀ xs)
        h p₀.A p₀.J s₂ j pairs (addr pre) y ∧
      PortShadow.Dual a.tab u d₀ h p₀ routes z s₃ ∧ z.pc=resume ∧
      Segment (PortController.step (PortDispatchLedger.body a ret front back) sc u) x z n ∧
      n≤dualSupplement a u.n c₀ deg+PortBill.cost (PortPrefix.diff
        (PortPrefix.spent u.n (finalBook u v s s₂ h j pairs)) (PortPrefix.spent u.n v))
        (PortResidual.tariff a c₀ deg u.n) := by
  have dc : PortCopyWalk.minimum a≤c₀ := Nat.le_trans (Nat.le_max_left _ _) hc
  have dp : Device.quota a≤c₀ := Nat.le_trans (Nat.le_max_right _ _) hc
  obtain ⟨w,y,s₂,j,pairs,n,out,ready,linked,e,first,pay⟩ :=
    PortTwin.Masks.execute ok sched input desk none empty unused legal dc deg link pc free perm feed
  have sh : Shadow y p₀ h := by
    intro i mi
    rw [Cache.raw,Deck.value,e]
    exact shadow i mi
  have sep : p₀.U+2*physical u.n≤p₀.old := by
    have low := region.place.lowerZone legal
    have order := region.low
    have shadow := region.shadow
    have ku := region.place.queue
    have km := region.place.mask
    omega
  obtain ⟨pos,z,s₃,p,done⟩:=closeDual a dp deg legal ok busy routes out ready linked feed.room sh
    sep region.shadow.2
  obtain ⟨k,time,cost⟩:=invoke link.returning pos p
  refine ⟨w,y,s₂,j,pairs,_,s₃,_,out,dualRelocate done _,rfl,PortController.join first time,?_⟩
  unfold dualSupplement
  omega


#print axioms dualSite
#print axioms DualSite.returning
#print axioms dualExecute

end Trim
end PortGauge
