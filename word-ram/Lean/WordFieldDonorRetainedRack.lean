import WordFieldDonorRackBundle

/-! Complete post-replay physical suffix: reindex, retag, clear, install signed charges, trim masks, materialize the scan and perform the actual tight-pivot edits. -/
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

open Reroll (orderBound)
open Polish (freshMatrix)
open PortCopyWalk (Done)

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
    {sc : Scalars P}

theorem retainedNativeSource (legal : u.Legal) (ok : h.Contact sc u)
    (q : Done t u d₀ (initialLabels u h.board.B) v s x r₀ h xs xs₀ resume y)
    (a : Resident t u h.board p₀ y) :
    ∃ z,Runs sc u (Polish.pivotReset t) y z (Polish.pivotFee t u.n (count u)) ∧
      Resident t u h.board p₀ z ∧ Banks t u d₀ (initialLabels u h.board.B') z ∧
      Live t u (FiveStore.initial (freshMatrix h)) z ∧ z.value=y.value ∧ z.result=y.result ∧
      ∀i,p₀.E≤i → i<p₀.R → z.index i=y.index i := by
  have ret := q.returned
  have live := ret.current.buffer
  have small := (boundsOnNativeRack ok q).2
  have r := a.supplyNativeRack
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
  have area := a.place.lowerZoneNativeRack legal
  have ytop := a.room
  have grow := ready.grown
  have ft := Deck.floor t u.n
  refine ⟨z,(p.seq p₁).seq o,a.afterResetNativeRack legal ready l,l.banks b (Polish.identify ok ret.rows ret.cols),
    post,l.value.trans ready.value,l.result.trans ready.result,
    fun i h j=>(l.keep _ (by omega) (by omega)).trans (ready.keep _ (by omega) (by omega) (by omega))⟩



#print axioms retainedNativeSource
end Trim
end PortGauge
