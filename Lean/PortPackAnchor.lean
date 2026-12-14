import PortPackReturn
import PortChartBoundaryRenewal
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
open Reroll (orderBound)
open Polish (freshMatrix)
open PortCopyWalk (Done)

structure Anchor (t : Table) (u : Input F P) (p : Region) (x y : Ctrl F P) : Prop where
  base : x.index (header t+1)≤y.index (header t+1)
  keep : ∀ i,extent t u≤i→i<p.T→y.index i=x.index i

theorem Anchor.thenStep (b : Anchor t u p₀ x y) (e : Anchor t u p₀ y z) :
    Anchor t u p₀ x z :=
  ⟨Nat.le_trans b.base e.base,fun _ l r=>(e.keep _ l r).trans (b.keep _ l r)⟩

theorem Anchor.relocate (b : Anchor t u p₀ x y) (i : Nat) : Anchor t u p₀ x (jump y i) :=
  ⟨b.base,b.keep⟩

theorem Anchor.arena (b : Anchor t u p₀ x y) (f : Yard.Fenced t u R h.board p₀)
    (a : Arena t u R x) : Arena t u R y := by
  have low : extent t u≤PortFreshBank.top t u := by
    unfold PortFreshBank.top PortFreshBank.base; omega
  have up:=a.above
  have high:=f.fixed
  exact ⟨a.above,Nat.le_trans a.safe b.base,(b.keep _ low (by omega)).trans a.first,
    (b.keep _ (by omega) (by omega)).trans a.last⟩

theorem Shield.anchor (b : Shield t u p₀ x y) (a : Placement t u h.board p₀) (legal : u.Legal) :
    Anchor t u p₀ x y := by
  have low:=a.lowerZone legal
  have mm:=a.mask
  have lim : positions t u≤extent t u:=Nat.le_add_right _ _
  have pos : positions t u=queueBase t u+2*physical u.n:=rfl
  have floor := (orderBound legal t).1
  exact ⟨b.base,fun _ l r=>b.keep _ (by omega) r (by omega)⟩

theorem retainedAnchor (legal : u.Legal) (ok : h.Contact sc u)
    (q : Done t u d₀ (initialLabels u h.board.B) v s x r₀ h xs xs₀ resume y)
    (a : Resident t u h.board p₀ y) :
    ∃ z,Runs sc u (Polish.pivotReset t) y z (Polish.pivotFee t u.n (count u)) ∧
      Resident t u h.board p₀ z ∧ Banks t u d₀ (initialLabels u h.board.B') z ∧
      Live t u (FiveStore.initial (freshMatrix h)) z ∧ z.value=y.value ∧ z.result=y.result ∧
      (∀i,p₀.E≤i → i<p₀.R → z.index i=y.index i) ∧ Anchor t u p₀ y z := by
  have ret := q.returned
  have live := ret.current.buffer
  have small := (boundsOn ok q).2
  have r := a.supply
  obtain ⟨m,p,⟨v₁,f,g⟩,maps⟩ := Reroll.makeMapsRun sc legal q.spool live.live.factors.dim r
    (by rw [←List.length_append];exact small)
  rw [Reroll.routedEq ok.annotation ret.rows ret.cols ret.legal,
    Reroll.routedEq ok.annotation ret.rows ret.cols ret.legal] at maps
  have low := r.lower
  have mid := r.middle
  have hi := r.upper
  have lim := r.limit
  have gap := r.gap
  have hd := ceiling t
  have top : v₁.index (header t+1)=y.index (header t+1) := f.same _ (by omega)
  unfold Reroll.control at low
  have live' := g.live (f.live live) (by omega) (by omega)
  obtain ⟨w,p₁,d⟩ := Reroll.run sc live' maps
    (fun i _ j _=>Reroll.padded q.congruent q.small (Reroll.offRack h.board) i j)
  have ready := Reroll.Routed.from r f g d
  have b := Polish.routedBanks ready ret.current.banks
    (by have := (orderBound legal t).2.2;have := r.lower;omega)
  obtain ⟨z,o,l,post⟩ := Polish.relabelRun sc ready.live b
  have order := a.place.order
  have area := a.place.lowerZone legal
  have ytop := a.room
  have grow := ready.grown
  have ft := Deck.floor t u.n
  refine ⟨z,(p.seq p₁).seq o,a.afterReset legal ready l,l.banks b (Polish.identify ok ret.rows ret.cols),
    post,l.value.trans ready.value,l.result.trans ready.result,
    fun i h j=>(l.keep _ (by omega) (by omega)).trans (ready.keep _ (by omega) (by omega) (by omega)),?_⟩
  have alloc:=l.base
  refine ⟨by omega,?_⟩
  intro i lo hi
  have pp : positions t u≤extent t u := Nat.le_add_right _ _
  have pq : queueBase t u≤positions t u := Nat.le_add_right _ _
  have bb:=(orderBound legal t).1
  exact (l.keep _ (by omega) (.inr lo)).trans (ready.keep _ (by omega) (by omega) (.inl hi))



#print axioms Anchor.thenStep
#print axioms Anchor.arena
#print axioms Shield.anchor
#print axioms retainedAnchor
end Trim
end PortGauge
