import PortScrubLaunch
import PortPulseTrace
import PortClipVacant
import PortArmSwept

/-! Every strict-probe visit retains the *same* ambient representation
that came with the circuit. The log of an actual matrix edit is its
scrub history, not a fictitious zero-priced fresh search. -/
namespace PortScrub
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open TensorBlocks (Table)
open PortRoster (Roster Encoded Layout)
open PortScanArena (Arena Protected mark)
open StencilPort (header)
open ForestLine.Executable (Desk Frontline)
open PortClip (Circuit noted pending awakening)
open BoardCalendar (Log History)
open PortChart.Exit (Books)
open PortChart.Exit.Sweeper (Clear)
open PortPulse (Archive wakeAt)
open PortPivot (Bid)
open FiveStore (Store)
open PortLedger (Record)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {d : Bid} {x y z : Ctrl F P}
    {i j k n R : Nat} {xs : List Nat} {r : Roster}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {z₀ : Record} {q : Log F P} {sc : Scalars P}
  {L : Type} {A : L→Nat→F} {rs : List L} {E : List Nat} {f : Frontline F P}
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {v : PortPrefix.Book F P} {s : Store F} {S : Labels} {w : Books P} {archive : Archive}
open PortChart.Exit.Sweeper (Within Plays Cue deck order sweep Complete Present Realized doneOnce)
open PortChart.Exit.Sweeper.Driver (price program)
open PortChart.Replay (Untouched)
open PortClip (Owners Tags)
variable {ds es : List Cue} {postS : Store F}
open PortFreshBank (Session)
open PortChart.Exit.Sweeper (Pass Visit erase bud)
open PortClipVacant (Zero)
variable {g : Frontline F P} {steps : List Nat}

theorem visitSession (h : Session t u z₀ sc A rs E q f x xs)
    (visit : Visit sc u w f i g) :
    ∃ q',Session t u z₀ sc A rs E q' g x xs ∧ History sc q q' := by
  cases visit with
  | skip => exact ⟨q,h,.same _⟩
  | @edit r ready p key =>
    have a := h.armed.ready
    have v := a.live
    refine ⟨q.scrub i r,⟨?_,⟨⟨p.ready v a.side,a.side,p.scrubGrounded v a.side a.table
      (bud ready p key),a.active,?_⟩,h.armed.quiet⟩,⟨h.ready.space,h.ready.stored,
      h.ready.stock.toReady.scrub _ _,h.ready.stock.account⟩,h.meter.scrub _ _,h.cover,
      h.reverse.cleared _ _⟩,Log.scrubbed⟩
    · change q.desk.scrub i r=f.desk.scrub i r
      rw [h.desk]
    intro j m idle
    obtain ⟨z,b,s⟩ := a.rest j m idle
    refine ⟨⟨z.apart,z.active,z.live,z.node⟩,b,?_⟩
    change match f.mark (f.desk.s.g.block j) with
      | none => f.desk.Lone (f.desk.s.g.block j)
      | some d => f.desk.spareBud d ∧ d=(f.pool j).stem
    exact s

theorem phaseSession (h : Session t u z₀ sc A rs E q f x xs)
    (trail : Pass sc u w f steps g) :
    ∃ q',Session t u z₀ sc A rs E q' g x xs ∧ History sc q q' := by
  induction trail generalizing q with
  | stop => exact ⟨q,h,.same _⟩
  | more p _ ih =>
    obtain ⟨q₁,v,r⟩ := visitSession h p
    obtain ⟨q₂,e,b⟩ := ih v
    exact ⟨q₂,e,.thenDo r b⟩

theorem unchanged (trail : Pass sc u w f steps g) :
    g.desk.shelf.rows=f.desk.shelf.rows ∧ g.desk.shelf.cols=f.desk.shelf.cols := by
  induction trail with
  | stop => exact ⟨rfl,rfl⟩
  | more p _ ih => cases p <;> exact ih

theorem emptySlots (h : Zero (FiveStore.eval s) xs) (played : Plays n s es postS) :
    Zero (FiveStore.eval postS) xs := by
  induction played with
  | stop => exact h
  | @fire st mid last e rest legal hit _ ih =>
    apply ih
    rw [FiveStore.step_exact hit]
    cases a : e.column
    · simp only [Cue.code,StencilGraft.op,a,Bool.false_eq_true,ite_false]
      exact h.row _ _ _
    simp only [Cue.code,StencilGraft.op,a,ite_true]
    exact h.col _ _ _

theorem supported (h : Complete f s) (trail : Pass sc u w f (order f) g)
    (p : Plays n s (deck f (order f)) postS) (real : Realized g postS) :
    Complete g postS := by
  refine ⟨real,?_⟩
  unfold Present
  rw [trail.structural.2.2.2.1]
  exact p.support h.2 (fun _ m=>(List.mergeSort_perm _ _).mem_iff.mp
    (PortChart.Exit.Sweeper.aimed m))

#print axioms visitSession
#print axioms phaseSession
#print axioms unchanged
#print axioms emptySlots
#print axioms supported

end PortScrub
