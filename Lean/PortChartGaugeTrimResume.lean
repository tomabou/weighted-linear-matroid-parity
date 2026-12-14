import PortChartGaugeTrimExecute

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

theorem retained (legal : u.Legal) (ok : h.Contact sc u)
    (q : Done t u d₀ (initialLabels u h.board.B) v s x r₀ h xs xs₀ resume y)
    (a : Resident t u h.board p₀ y) :
    ∃ z,Runs sc u (Polish.pivotReset t) y z (Polish.pivotFee t u.n (count u)) ∧
      Resident t u h.board p₀ z ∧ Banks t u d₀ (initialLabels u h.board.B') z ∧
      Live t u (FiveStore.initial (freshMatrix h)) z ∧ z.value=y.value ∧ z.result=y.result ∧
      ∀i,p₀.E≤i → i<p₀.R → z.index i=y.index i := by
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
    fun i h j=>(l.keep _ (by omega) (by omega)).trans (ready.keep _ (by omega) (by omega) (by omega))⟩


def postCmd (a : Recipe .rect (2*l) (4*l+1)) := normalize a ;;ₚ gauge a

def resumeFee (a : Recipe .rect (2*l) (4*l+1)) (n g c deg old new j k : Nat) :=
  normalFee a n g (old+2*new) j+gaugeFee a n c deg new k

theorem resumeRun (a : Recipe .rect (2*l) (4*l+1)) (hc : Device.quota a≤c₀) (deg : Nat)
    (legal : u.Legal) (ok : h.Contact sc u) (busy : h.Busy u) (routes : Nat→List Nat)
    (q : Done a.tab u d₀ (initialLabels u h.board.B) v s x r₀ h xs xs₀ resume y)
    (p : Resident a.tab u h.board p₀ y) (shadow : Shadow y p₀ h) :
    ∃ z s₂ j k,Runs sc u (postCmd a) y z
      (resumeFee a u.n (count u) c₀ deg h.board.old.length h.board.new.length j k) ∧
      Scene a.tab u (Heritage.post h routes) (reserve h.board) p₀.M p₀.A z s₂ p₀.E [] ∧
      Last a.tab u h p₀ z ∧ Banks a.tab u d₀ (initialLabels u h.board.B') z ∧ z.result=y.result ∧
      (∀i,p₀.E≤i → i<p₀.R → z.index i=y.index i) ∧
      (j+k)*width u.n+FiveStore.width s₂≤2*h.board.old.length+5*h.board.new.length ∧
      2*(h.board.old++h.board.new).length≤physical u.n := by
  obtain ⟨w,r,p',bank,live,val,res,keep⟩ := retained legal ok q p
  obtain ⟨m,s₁,j,g,e,cost,f,live'⟩ := Polish.cleanRun a ok (p'.bundle legal) live (FiveStore.initial_exact _)
  have low := p.place.lowerZone legal
  have ord := p.place.order
  have step := p.place.mask
  have zero : FiveStore.width (FiveStore.initial (Polish.freshMatrix h))=0 := rfl
  rw [zero,Nat.zero_add] at cost
  have bb := f.banks bank (by omega) (by omega) (by omega)
  have shadow' : Shadow m p₀ h := by
    intro i mi
    rw [Cache.raw,Deck.value,f.value,val]
    exact shadow _ mi
  obtain ⟨bound,size⟩ := boundsOn ok q
  obtain ⟨z,s₂,k,o,scene,last,shield,above,edits,many⟩ :=
    gaugeRun a hc deg legal ok busy routes (p'.peeled legal f) live' bound size e shadow'
  refine ⟨z,s₂,j,k,(r.seq g).seq o,scene,last,shield.banks p.place legal bb,
    shield.result.trans (f.result.trans res),?_,?_,many⟩
  · intro i l h
    exact (above _ l h).trans ((f.keep _ (by omega) (by omega) (by omega)).trans (keep _ l h))
  rw [Nat.add_mul]
  omega

#print axioms resumeRun
end Trim
end PortGauge
