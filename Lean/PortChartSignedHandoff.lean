import PortChartSignedJournal
import PortMaskClean
import BoardChronicleTiles

/-! Clock-to-release boundary. Persist unallocated lanes through the
sweep, identify the selected descriptor in the actual price arena, and
bind the split to its one forced processor and single charged event. -/
namespace PortEpoch.Later
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical Word
open PortChart.Exit
open PortBill (physical)
open ForestLine.Executable (Desk)
open TensorBlocks (Table)
open PortRoster (Roster)
open PortPivot (Bid)
open PortPrefix (Book)
open FiveStore (Store)
open PortChart.Exit.RoundState.Rotor (Sheet Ready)
open PortChart.Exit.SignedSweep (populateVia populatedVia Flags)
open PortChart.Exit.Sweeper (Realized)
open PortOwnerView (View)
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {V : Book F P} {t : Table} {x : Ctrl F P}


open PortChart.Exit.SignedSweep (ring ringFee Pulse)
open PortChart.Exit.RoundState.Rotor (Tracked)
open PortOuterDebit (put)
open BoardCalendar (Sample Log)
open ParityGuard (Closed)
open ParityPrice (Lex)
open PortChart.Exit.Reopen (bud)
variable {y z : Ctrl F P} {δ : Lex P} {e : Store F} {D : Job F P}
  {d : PortLedger.Record} {g : Live t sc u V x}

open StencilPort (header)
open PortChart.Exit.SignedSweep (Observed runView)
open PortCue (sweptBook)
open PortOwnerView (reshape)
variable {label : Nat→Nat}

open PortChart.Exit.Chronicle (Cash Tail Journal)
open PortPrefix (Extends size diff spent)
open RoundState.Rotor (Debit)
variable {l:Log F P} {pts:List (Sample F P)}

open PortChart.Exit.Chronicle (tileRequest dust AllChildren Finished)
open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files (zeroCell priceAt)
open PortChart.Exit.Station (forgetKey)
open PortChart.Exit (Pocket)
open FiveStore (eval)
variable {t₀ b₀ k : Nat} {p : Pocket F P}
variable (q:Toll g y z e δ)
include q
theorem Toll.result : y.result=x.result := by
  obtain ⟨b,c,h,safe,_,_,m⟩:=q.hit.device.seen
  obtain ⟨_,flow,cap⟩:=h.trace
  exact m.result.trans (safe.store.res.trans (cap.result.trans (flow.res.trans q.scan.result)))

theorem Toll.hollow {L : List Nat} (prev:PortTwin.Hollow L (eval g.s)) :
    PortTwin.Hollow L (eval e) :=
  prev.play q.scan.plays

theorem Toll.freshBeyond {K:Nat} (prev:∀i,K≤i→StencilClipSpec.fresh (eval g.s) i i) :
    ∀i,K≤i→StencilClipSpec.fresh (eval e) i i := by
  have old:PortTwin.Hollow (List.range K) (eval g.s) :=
    fun i no=>prev i (Nat.le_of_not_lt (fun lt=>no (List.mem_range.mpr lt)))
  exact fun i hi=>q.hollow old i (fun m=>Nat.not_lt_of_le hi (List.mem_range.mp m))

theorem Toll.preserve (l:Log F P) (off:y.index 87=0)
    (prev:∀i,g.X.line.desk.vacant≤i→StencilClipSpec.fresh (eval g.s) i i) :
    ∀i,(q.after l off).X.line.desk.vacant≤i→StencilClipSpec.fresh (eval (q.after l off).s) i i := by
  change ∀i,(Sweeper.sweep g.X.line).desk.vacant≤i→StencilClipSpec.fresh (eval e) i i
  unfold ForestLine.Executable.Desk.vacant
  rw [q.scan.path.structural.2.2.2.1]
  exact q.freshBeyond prev

theorem Toll.disclose (hot:y.index 87≠0) (names:(q.timer l).s.FreePair t₀ b₀) :
    ∃k p, RoundState.Release (g.ready.before q.closed).state (q.timer l).s δ t₀ b₀ k p ∧
      y.index 87=1 ∧ y.index (zeroCell g.R (PortBill.physical u.n))=
        priceAt (vault u.n g.R) g.num k ∧ y.index (priceAt (vault u.n g.R) g.num k+2)=k := by
  have evt:=q.hit.event
  obtain ⟨test,cap⟩:=q.hit.hot hot
  obtain ⟨j,h,old⟩:=(g.ready.before q.closed).state.releaseFresh rfl
    evt.closed evt.timed evt.pos cap names
  exact ⟨j,h,old,test,(q.hit.device.outcome q.reloaded.ready).2.2.2.2 _ old.selected⟩

theorem Toll.billed (h:Journaled g d label pts l) (hot:y.index 87≠0)
    (names:(q.timer l).s.FreePair t₀ b₀)
    (old:RoundState.Release (g.ready.before q.closed).state (q.timer l).s δ t₀ b₀ k p) :
    ∃E,dust E+(tileRequest u g.X.pre.line g.X.book g.X.routes g.X.pages k).units.length≤dust d ∧
      AllChildren g.X.book k d E ∧
      Finished sc u p (forgetKey (g.X.pre.shift δ).book k) t₀ b₀ d E ∧
      Debit g.ready d (g.ready.spent q.closed (q.timer l).s δ t₀ p) E (.expire g.X p) :=
  g.ready.entire h.active q.closed rfl (fun _=>names) q.hit.event (q.hit.hot hot).2 old

#print axioms Toll.result
#print axioms Toll.hollow
#print axioms Toll.freshBeyond
#print axioms Toll.preserve
#print axioms Toll.disclose
#print axioms Toll.billed
end PortEpoch.Later
