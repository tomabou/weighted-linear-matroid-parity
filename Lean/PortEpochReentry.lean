import PortEpochPinned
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
open Reroll (orderBound)
open Polish (freshMatrix)
open PortCopyWalk (EpochDone)


open Reroll (swaps actualSlot)
theorem boundsEpoch (ok : h.Contact sc u)
    (q : EpochDone t u d₀ S₀ v s x r₀ h xs xs₀ resume y) :
    (∀i∈(rack h.board).axes,i<physical u.n) ∧ (rack h.board).axes.length≤physical u.n := by
  have small (i : Nat) (mi : i∈(rack h.board).axes) : i<physical u.n := by
    have bound := q.small _ mi
    rw [actualSlot ok.annotation q.returned.rows q.returned.cols] at bound
    by_cases a : i<physical u.n
    · exact a
    rw [highFixed q.returned.legal (by omega)] at bound
    exact bound
  refine ⟨small,?_⟩
  have sub : (rack h.board).axes⊆List.range (physical u.n) :=
    fun _ m=>List.mem_range.mpr (small _ m)
  by_cases l : (rack h.board).axes.length≤physical u.n
  · exact l
  have big := (ParityAcyclic.full ok.vault.grounded.sparse.1 sub (by rw [List.length_range];omega)).length_eq
  rw [List.length_range] at big
  omega


theorem retainedEpoch (legal : u.Legal) (ok : h.Contact sc u)
    (q : EpochDone t u d₀ (initialLabels u h.board.B) v s x r₀ h xs xs₀ resume y)
    (a : Resident t u h.board p₀ y) :
    ∃ z,Runs sc u (Polish.pivotReset t) y z (Polish.pivotFee t u.n (count u)) ∧
      Resident t u h.board p₀ z ∧ Banks t u d₀ (initialLabels u h.board.B') z ∧
      Live t u (FiveStore.initial (freshMatrix h)) z ∧ z.value=y.value ∧ z.result=y.result ∧
      (∀i,p₀.E≤i → i<p₀.R → z.index i=y.index i) ∧ Anchor t u p₀ y z := by
  have ret := q.returned
  have live := ret.current.buffer
  have small := (boundsEpoch ok q).2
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




open PortTwin.Masks (Crossing)
variable {storage : Nat→Nat→List Nat}

theorem recordedEpoch (a : Recipe .rect (2*l) (4*l+1)) (c₀ : Nat) (deg : Nat)
    (legal : u.Legal) (ok : h.Contact sc u) (routes : Nat→List Nat)
    (q : EpochDone a.tab u d₀ (initialLabels u h.board.B) v s x r₀ h xs xs₀ resume y)
    (p : Resident a.tab u h.board p₀ y) (shadow : Shadow y p₀ h)
    (region : Yard.Fenced a.tab u R h.board p₀) (ar : Arena a.tab u R y)
    (log : y.index (control a.tab u.n+17)=p₀.A) (recording : Recording a sc u h p₀ routes c₀ deg) :
    ∃ z s₂ j k,Runs sc u (replayRecorded a) y z
      (resumeFee a u.n (count u) c₀ deg h.board.old.length h.board.new.length j k+allowance u.n) ∧
      Scene a.tab u (Heritage.post h routes) (reserve h.board) p₀.M p₀.A z s₂ p₀.E [] ∧
      Last a.tab u h p₀ z ∧ Banks a.tab u d₀ (initialLabels u h.board.B') z ∧ z.result=y.result ∧
      (∀i,p₀.E≤i → i<p₀.R → z.index i=y.index i) ∧
      (j+k)*width u.n+FiveStore.width s₂≤2*h.board.old.length+5*h.board.new.length ∧
      2*(h.board.old++h.board.new).length≤physical u.n ∧
      PortShadow.Layer (physical u.n) p₀.S p₀.D h z ∧ Logged h p₀.A z ∧ Anchor a.tab u p₀ y z := by
  obtain ⟨w,r,p',bank,live,val,res,keep,one⟩ := retainedEpoch legal ok q p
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
  obtain ⟨bound,size⟩ := boundsEpoch ok q
  have stage : Shield a.tab u p₀ w m :=
    ⟨f.alloc,fun _ l r k=>f.keep _ l (by omega) k,f.result⟩
  have two := one.thenStep (stage.anchor p.place legal)
  obtain ⟨ptr,room,gap⟩:=logfile region legal two ar log
  obtain ⟨z,s₂,k,o,scene,last,shield,above,edits,many,layer,logged⟩ :=
    recording _ _ (p'.peeled legal f) live' bound size e shadow' ptr room gap
  refine ⟨z,s₂,j,k,((r.seq g).seq o).mono (by unfold resumeFee normalFee allowance;omega),scene,last,shield.banks p.place legal bb,
    shield.result.trans (f.result.trans res),?_,?_,many,layer,logged,two.thenStep (shield.anchor p.place legal)⟩
  · intro i l h
    exact (above _ l h).trans ((f.keep _ (by omega) (by omega) (by omega)).trans (keep _ l h))
  rw [Nat.add_mul]
  omega

theorem closeEpoch (a : Recipe .rect (2*l) (4*l+1)) (hc : Device.quota a≤c₀) (deg : Nat)
    (legal : u.Legal) (ok : h.Contact sc u) (routes : Nat→List Nat)
    (q : EpochComplete a.tab u d₀ (initialLabels u h.board.B) v s x r₀ h p₀.A p₀.J s₂ j xs₀ resume y)
    (p : Resident a.tab u h.board p₀ y) (linked : Backup.Linked (physical u.n) p₀ y h.board)
    (room : Backup.room (physical u.n) p₀ (h.board.old++h.board.new).length)
    (shadow : Shadow y p₀ h)
    (region : Yard.Fenced a.tab u R h.board p₀) (ar : Arena a.tab u R y)
    (log : y.index (control a.tab u.n+17)=p₀.A) (recording : Recording a sc u h p₀ routes c₀ deg) :
    y.pc=resume ∧ ∃ z s₃, Runs sc u (replayRecorded a) y z (passFee a u.n c₀ deg+allowance u.n) ∧
      Closed a.tab u d₀ h p₀ routes z s₃ ∧
      PortShadow.Layer (physical u.n) p₀.S p₀.D h z ∧ Logged h p₀.A z ∧ Anchor a.tab u p₀ y z := by
  obtain ⟨x₁,x₂,L,_,_,done,_⟩:=q.core
  obtain ⟨z,s₃,i,k,r,scene,last,b,empty,keep,edits,few,layer,logged,b₁⟩:=
    recordedEpoch a c₀ deg legal ok routes done p shadow region ar log recording
  refine ⟨done.returned.pc,z,s₃,r.mono ?_,⟨scene,last,linked.move ?_,b,
    empty.trans done.returned.current.empty,few⟩,layer,logged,b₁⟩
  · have hn := Nat.lt_of_lt_of_le legal.1 legal.2.1
    have f := few
    rw [List.length_append] at f
    refine Nat.add_le_add (paid a hn hc _ _ _ _ _ _ ?_ f (by omega)) (Nat.le_refl _)
    have m := legal.2.1
    unfold count physical Input.n at *
    omega
  intro i lo hi
  have l := p.place.axes
  unfold Backup.base at lo hi
  unfold Backup.room at room
  exact keep _ (by omega) (by omega)


#print axioms recordedEpoch
#print axioms closeEpoch
end Trim
end PortGauge

