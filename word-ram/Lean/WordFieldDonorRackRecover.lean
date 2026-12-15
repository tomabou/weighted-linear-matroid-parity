import PortChartGaugeTrimMove
import PortCopyExecute

/-! The actual charged copy/pivot replay is sufficient input. No assumed installation matrix, slot maps, row-side witness, or post-pivot label bound. -/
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

open Reroll (swaps actualSlot orderBound)
open Polish (freshMatrix)
open PortCopyWalk (Done)

variable [Field F]

theorem highFixedNativeRack (a : PortPivotSeries.Legal N mat xs₀) (hi : N≤i) :
    swaps xs₀ i=i := by
  induction xs₀ generalizing mat with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨d,r⟩ := p
    have l := a.1
    have h := a.2.1
    rw [swaps,PortSlotBijection.swap,ite_eq_right (by omega : i≠d),ite_eq_right (by omega : i≠r)]
    exact ih a.2.2.2

variable [DecidableEq F]
theorem Resident.supplyNativeRack (a : Resident t u b p₀ x) :
    Reroll.Supply t u x (rack b).rows (rack b).cols p₀.T p₀.X p₀.Y p₀.V := by
  have h := a.place.order
  have bnd := a.room
  exact ⟨⟨a.ctrl.rows,a.ctrl.labels,a.ctrl.colLabels,a.ctrl.endLabels⟩,by omega,by omega,
    a.place.split,a.place.close,by omega,a.raw⟩

theorem Resident.importedNativeRack (legal : u.Legal) (a : Resident t u b p₀ x)
    (q : PortCopyWalk.Still t u x y p₀.A) : Resident t u b p₀ y := by
  have h : extent t u+physical u.n≤control t u.n := (orderBound legal t).2.2
  exact a.move (fun _ l r _=>q.keep _ (by omega) r) q.alloc (a.due.move q.value)

theorem Resident.afterResetNativeRack (legal : u.Legal) (a : Resident t u b p₀ x)
    (r : Reroll.Routed t u x w mat p₀.T) (l : Polish.Labelled t u w y) :
    Resident t u b p₀ y := by
  have h := (orderBound legal t).2.2
  have lo := Reroll.controlFloor t u.n
  have up := a.room
  have more := r.grown
  exact a.move (fun _ low high sep=>
    (l.keep _ (by omega) (by omega)).trans (r.keep _
      (by unfold Reroll.control at low;omega) (by omega) sep)) (by rw [l.base];omega)
      (a.due.move (l.value.trans r.value))

variable [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
    {sc : Scalars P}

theorem boundsOnNativeRack (ok : h.Contact sc u)
    (q : Done t u d₀ S₀ v s x r₀ h xs xs₀ resume y) :
    (∀i∈(rack h.board).axes,i<physical u.n) ∧ (rack h.board).axes.length≤physical u.n := by
  have small (i : Nat) (mi : i∈(rack h.board).axes) : i<physical u.n := by
    have bound := q.small _ mi
    rw [actualSlot ok.annotation q.returned.rows q.returned.cols] at bound
    by_cases a : i<physical u.n
    · exact a
    rw [highFixedNativeRack q.returned.legal (by omega)] at bound
    exact bound
  refine ⟨small,?_⟩
  have sub : (rack h.board).axes⊆List.range (physical u.n) :=
    fun _ m=>List.mem_range.mpr (small _ m)
  by_cases l : (rack h.board).axes.length≤physical u.n
  · exact l
  have big := (ParityAcyclic.full ok.vault.grounded.sparse.1 sub (by rw [List.length_range];omega)).length_eq
  rw [List.length_range] at big
  omega

theorem resetNativeRack (legal : u.Legal) (ok : h.Contact sc u)
    (q : Done t u d₀ (initialLabels u h.board.B) v s x r₀ h xs xs₀ resume y)
    (a : Resident t u h.board p₀ y) :
    ∃ z,Runs sc u (Polish.pivotReset t) y z (Polish.pivotFee t u.n (count u)) ∧
      Resident t u h.board p₀ z ∧ Banks t u d₀ (initialLabels u h.board.B') z ∧
      Live t u (FiveStore.initial (freshMatrix h)) z ∧ z.value=y.value ∧ z.result=y.result ∧
      ∀i,3≤i → i<y.index 2 → z.field i=y.field i := by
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
  exact ⟨z,(p.seq p₁).seq o,a.afterResetNativeRack legal ready l,l.banks b (Polish.identify ok ret.rows ret.cols),
    post,l.value.trans ready.value,l.result.trans ready.result,
    fun i h j=>(congrFun l.field i).trans (ready.field _ h j)⟩

#print axioms boundsOnNativeRack
#print axioms resetNativeRack
end Trim
end PortGauge
