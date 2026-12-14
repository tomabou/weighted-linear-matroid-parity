import PortChartGaugeYardStart

/-! Single physical continuation from the signed cap and selected walk through both masks, support peeling, all pivots, gauge search, price rebasing and shadow publication. Administrative and exchange-history premises remain explicit. -/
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
open PortCopyWalk (make finalBook Complete)
open PortTrace (Schedule)
open PortWalkPath (Prepared)
open PortBill (lines)
open BoardCalendar (Log)
open PortReplayAt (place Installed)
variable {ret reject root c₀ : Nat} {front back onset more : Program}
    {q₀ : Log F P} {pool : List Nat} {e : PortLedger.Record}

def bridge (a : Recipe .rect (2*l) (4*l+1)) (copy : Bool) (onset : Program) (resume : Nat) :=
  addr (dualEntry a (place (pre a.tab copy) onset 0) resume)
def opening (a : Recipe .rect (2*l) (4*l+1)) (copy : Bool) (onset : Program) (resume : Nat) :=
  place (pre a.tab copy) onset (bridge a copy onset resume)
def Site (a : Recipe .rect (2*l) (4*l+1)) (copy : Bool) (ret : Nat) (front back : Program)
    (reject resume : Nat) (onset more : Program) :=
  DualSite a ret front back reject resume (opening a copy onset resume) more

theorem entryEq (a : Recipe .rect (2*l) (4*l+1)) (copy : Bool) (onset : Program) (resume : Nat) :
    bridge a copy onset resume=addr (dualEntry a (opening a copy onset resume) resume) := by
  unfold bridge addr dualEntry opening place
  simp only [List.length_append,Cmd.length,List.length_cons,List.length_nil]

theorem site (a : Recipe .rect (2*l) (4*l+1)) (copy : Bool) (ret : Nat) (front gap onset : Program)
    (reject resume : Nat) (more : Program) :
    ∃ tail, Site a copy ret front (PortRelease.back a ret front gap tail) reject resume
      (PortPeelSite.pre a ret front gap onset) more := by
  let p:=PortPeelSite.pre a ret front gap onset
  let extra:=(pre a.tab copy).emit (addr p) ++ [Inst.jump (bridge a copy p resume)]
  have eq : PortPeelSite.pre a ret front gap (onset++extra)=opening a copy p resume := by
    simp only [PortPeelSite.pre,PortChart.commit,opening,place,p,extra,List.append_assoc]
  obtain ⟨tail,h⟩:=dualSite a ret front gap (onset++extra) reject resume more
  rw [eq] at h
  exact ⟨tail,h⟩

theorem installed (site : Site a copy ret front back reject resume onset more) :
    Installed (PortDispatchLedger.body a ret front back) (pre a.tab copy) onset
      (bridge a copy onset resume) := by
  obtain ⟨after,eq⟩:=DualSite.returning site
  unfold Installed
  rw [eq]
  let p:=opening a copy onset resume
  refine ⟨(postCmd a ;;ₚ PortShadow.dual a.tab).emit (addr p) ++ [Inst.jump resume] ++ after,?_⟩
  simp only [p,opening,place,List.append_assoc]

def supplement (a : Recipe .rect (2*l) (4*l+1)) (n c deg : Nat) :=
  preFee n+1+dualSupplement a n c deg


variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
    {sc : Scalars P}


theorem execute (ok : h.Contact sc u) (busy : h.Busy u) (routes : Nat→List Nat)
    (sched : Schedule (lines u.m u.n) (physical u.n) v.log)
    (input : Prepared a.tab u d₀ (initialLabels u h.board.B) v s x r₀ q₀ pool sched.record)
    (desk : q₀.desk=h.front.desk)
    (none : sched.record.inside=[]) (empty : PortLedger.cuts sched.record.start=[])
    (unused : sched.exchange.rows.length=0)
    (legal : u.Legal) (hc : minimum a≤c₀) (deg : Nat)
    (link : Site a copy ret front back reject resume onset more)
    (pc : x.pc=addr onset)
    (free : PortTwin.Vacant (eval s) h.board.newGates) (perm : xs.Perm (h.board.X++h.board.Y))
    (ar : Arena a.tab u R x) (base : control a.tab u.n+17≤R)
    (rec : Dossier copy a.tab u h R x xs) (shadow : Shadow x (allocate a.tab u R h.board) h) :
    let p:=allocate a.tab u R h.board
    ∃w y s₂ j pairs z s₃ n,
      Complete a.tab u d₀ (initialLabels u h.board.B) v s w (PortRoster.Picks.selected r₀ xs)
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
    dualExecute ok busy routes sched prepared desk none empty unused legal hc deg link
      (entryEq a copy onset resume) free perm done.feed old done.region
  refine ⟨w,y,s₂,j,pairs,z,s₃,_,out,post,loc,PortController.join seg next,?_⟩
  unfold supplement
  omega

#print axioms site
#print axioms execute

end Ink

end Yard
end Trim
end PortGauge
