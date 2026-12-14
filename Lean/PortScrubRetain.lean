import PortScrubDriver

/-! The sweep receipt carries its actual edits and final Store.
Reconstruct the full physical invariant without modifying the stock,
paid record, name directory, or any old role word. -/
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
open PortCue (SpentCue sweptBook)
open PortChart.Exit.Sweeper (Pass)
open PortFreshBank (Session)
open PortRawPath (Resident)
open PortWalkPath (Prepared)
variable {b : Log F P} {g : Frontline F P}

theorem Written.restock (p : Written t u x y postS)
    (h : Session t u z₀ sc A rs E q f x xs) : Session t u z₀ sc A rs E q f y xs :=
  ⟨h.desk,h.armed,h.ready.relinked p.frame p.buffer.live.dim,h.meter,h.cover,h.reverse⟩

theorem Written.resident (p : Written t u x y postS)
    (h : Circuit t u R d S v s x r q xs archive sc A rs E f w z₀)
    (trail : Pass sc u w f (order f) g) (paid : SpentCue u f v postS z₀) :
    Resident t u d S g.desk.shelf.rows g.desk.shelf.cols (sweptBook u f v) postS y r := by
  have a := h.prepared.resident
  have old := a.all
  have l := h.prepared.loaded.relinked p.frame p.buffer.live.dim
  rw [h.session.desk] at old
  obtain ⟨rows,cols⟩ := unchanged trail
  exact ⟨a.banks.frame p.frame,p.buffer,paid.held,p.res.trans a.empty,l.space.toLayout,
    p.data h.arena a.data,by rw [rows,cols];exact old⟩

theorem Written.prepared (p : Written t u x y postS)
    (h : Circuit t u R d S v s x r q xs archive sc A rs E f w z₀)
    (trail : Pass sc u w f (order f) g) (paid : SpentCue u f v postS z₀)
    (h' : Session t u z₀ sc A rs E b g y xs) (ok : Complete g postS) :
    Prepared t u d S (sweptBook u f v) postS y r b xs z₀ := by
  refine ⟨?_,h'.ready,h'.meter,?_⟩
  · rw [h'.desk]
    exact p.resident h trail paid
  rw [h'.desk]
  exact ok.1.1

theorem Written.owners (p : Written t u x y postS)
    (h : Circuit t u R d S v s x r q xs archive sc A rs E f w z₀)
    (trail : Pass sc u w f (order f) g)
    (h' : Session t u z₀ sc A rs E b g y xs) : Owners u R y b := by
  unfold Owners
  rw [h'.desk,trail.structural.1,←h.session.desk]
  apply h.owners.copy
  intro i lo hi
  unfold PortArm.limit at hi
  unfold mark at lo hi
  exact p.region h.arena _ (by omega) (by omega)

theorem Written.tags (p : Written t u x y postS)
    (h : Circuit t u R d S v s x r q xs archive sc A rs E f w z₀)
    (trail : Pass sc u w f (order f) g) : Tags u R y g := by
  unfold Tags
  rw [trail.structural.2.1]
  intro i l
  refine (p.region h.arena _ ?_ ?_).trans (h.tags i l)
  all_goals unfold PortArm.Donor.bank mark;omega

theorem Written.roles (p : Written t u x y postS)
    (h : Circuit t u R d S v s x r q xs archive sc A rs E f w z₀)
    (trail : Pass sc u w f (order f) g) (old : PortRole.Words u.n R x f.desk) :
    PortRole.Words u.n R y g.desk := by
  unfold PortRole.Words
  rw [trail.structural.1,trail.structural.2.2.2.1]
  exact old.copy (p.same h.arena) (bounded h)

theorem Written.retain (p : Written t u x y postS)
    (h : Circuit t u R d S v s x r q xs archive sc A rs E f w z₀)
    (trail : Pass sc u w f (order f) g) (path : Plays (physical u.n) s (deck f (order f)) postS)
    (ok : Complete g postS) (paid : SpentCue u f v postS z₀) :
    ∃ b,Circuit t u R d S (sweptBook u f v) postS y r b xs archive sc A rs E g w z₀ ∧
      History sc q b := by
  obtain ⟨b,a,history⟩ := phaseSession h.session trail
  have next := p.restock a
  exact ⟨b,⟨p.prepared h trail paid next ok,next,p.arena h.arena,p.owners h trail next,
    p.tags h trail,ok,emptySlots h.zero path,h.names.sweep trail,trail.phase h.phase,
    paid.linked⟩,history⟩

#print axioms Written.restock
#print axioms Written.resident
#print axioms Written.prepared
#print axioms Written.owners
#print axioms Written.tags
#print axioms Written.roles
#print axioms Written.retain

end PortScrub
