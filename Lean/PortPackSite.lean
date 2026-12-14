import PortPackTail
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


variable {tailCmd : Cmd}
def packEntry (tailCmd : Cmd) (a : Recipe .rect (2*l) (4*l+1)) (pre : Program) (resume : Nat) :=
  PortReplayAt.place (packTail a ;;ₚ tailCmd) pre resume

def PackSite (tailCmd : Cmd) (a : Recipe .rect (2*l) (4*l+1)) (ret : Nat) (front back : Program)
    (reject resume : Nat) (pre more : Program) :=
  Linked a ret front back reject (addr pre)
    (PortCopyWalk.after (make a) (boundary a.tab (packEntry tailCmd a pre resume))) more

theorem packSite (tailCmd : Cmd) (a : Recipe .rect (2*l) (4*l+1)) (ret : Nat) (front gap onset : Program)
    (reject resume : Nat) (more : Program) :
    ∃ tail, PackSite tailCmd a ret front (PortRelease.back a ret front gap tail) reject resume
      (PortPeelSite.pre a ret front gap onset) more := by
  let p := PortPeelSite.pre a ret front gap onset
  let extra := (packTail a ;;ₚ tailCmd).emit (addr p) ++ [Inst.jump resume]
  have eq : PortPeelSite.pre a ret front gap (onset++extra)=packEntry tailCmd a p resume := by
    simp only [PortPeelSite.pre,PortChart.commit,packEntry,PortReplayAt.place,p,extra,List.append_assoc]
  obtain ⟨tail,h⟩ := PortTwin.Masks.site a ret front gap (onset++extra) reject (addr p) more
  rw [eq] at h
  exact ⟨tail,h⟩

theorem PackSite.returning (link : PackSite tailCmd a ret front back reject resume pre more) :
    Installed (body a ret front back) (packTail a ;;ₚ tailCmd) pre resume := by
  obtain ⟨post,w⟩ := link.site.installed
  unfold Installed
  rw [w]
  simp only [PortReplayAt.place,PortRosterPath.start,PortCopyWalk.after,boundary,cutIn,packEntry,List.append_assoc]
  exact ⟨_,rfl⟩

def packSupplement (a : Recipe .rect (2*l) (4*l+1)) (n c deg extra : Nat) :=
  PortTwin.Masks.ceiling n+1+packFee a n c deg+extra

theorem packConditional (ok : h.Contact sc u) (renew : h.Renewal sc u routes storage)
    (sched : Schedule (lines u.m u.n) (physical u.n) v.log)
    (input : Prepared a.tab u d₀ (initialLabels u h.board.B) v s x r₀ q₀ pool sched.record)
    (desk : q₀.desk=h.front.desk)
    (none : sched.record.inside=[]) (empty : PortLedger.cuts sched.record.start=[])
    (unused : sched.exchange.rows.length=0)
    (legal : u.Legal) (hc : minimum a≤c₀) (deg : Nat)
    (link : PackSite tailCmd a ret front back reject resume pre more)
    (pc : x.pc=addr (packEntry tailCmd a pre resume))
    (free : PortTwin.Vacant (eval s) h.board.newGates) (perm : xs.Perm (h.board.X++h.board.Y))
    (feed : Feed a.tab u h p₀ x xs root) (shadow : Shadow x p₀ h)
    (region : Yard.Fenced a.tab u R h.board p₀) (ar : Arena a.tab u R x)
    (log : x.index (control a.tab u.n+17)=p₀.A)
    (recording : Recording a sc u h p₀ routes c₀ deg)
    {charge : Nat} {success : Ctrl F P→Prop}
    (finish : ∀ y,Pack.Finished sc a.tab u d₀ R h p₀ routes storage x y→
      ∃z, Runs sc u tailCmd y z charge ∧ success z) :
    ∃w y s₂ j pairs z n,
      Complete a.tab u d₀ (initialLabels u h.board.B) v s w (PortRoster.Picks.selected r₀ xs)
        h p₀.A p₀.J s₂ j pairs (addr pre) y ∧
      success z ∧
      Segment (PortController.step (PortDispatchLedger.body a ret front back) sc u) x (jump z resume) n ∧
      n≤packSupplement a u.n c₀ deg charge+PortBill.cost (PortPrefix.diff
        (PortPrefix.spent u.n (finalBook u v s s₂ h j pairs)) (PortPrefix.spent u.n v))
        (PortResidual.tariff a c₀ deg u.n) := by
  have dc : PortCopyWalk.minimum a≤c₀ := Nat.le_trans (Nat.le_max_left _ _) hc
  have dp : Device.quota a≤c₀ := Nat.le_trans (Nat.le_max_right _ _) hc
  obtain ⟨w,y,s₂,j,pairs,n,out,ready,linked,e,firstHold,first,pay⟩ :=
    PortTwin.Masks.cross ok sched input desk none empty unused legal dc deg link pc free perm feed
  have sh : Shadow y p₀ h := by
    intro i mi
    rw [Cache.raw,Deck.value,e]
    exact shadow i mi
  obtain ⟨pos,z,r,d⟩:=packedRun a dp deg legal ok renew out ready linked sh region ar log firstHold recording
  obtain ⟨z',tail,post⟩:=finish z d
  obtain ⟨k,time,cost⟩:=invoke link.returning pos (r.seq tail)
  refine ⟨w,y,s₂,j,pairs,z',_,out,post,PortController.join first time,?_⟩
  unfold packSupplement
  omega

#print axioms packSite
#print axioms PackSite.returning
#print axioms packConditional
end Trim
end PortGauge
