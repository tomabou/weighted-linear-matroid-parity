import PortChartContactRotate
import PortChartSignedFolios
import PortWordRun

/-!
# Signed contact → exact normalized exchange → dormant-aware restart

After a cross-root collision we execute the same pivot, chart rebasing,
postorder gauge and dormant roster construction as at first exposure.
The old search is not required to be forward; a fresh root budget is
restarted on the actual, possibly nonempty, surviving roster.
-/

namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable
open ParityDefect (defect)
open ParityBridge (Basis)
open PortPivot (normalized)
open Reopen Reopen.Gauge Reopen.Gauge.Heritage Reopen.Gauge.Mixed
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
set_option maxRecDepth 7000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w : Books P}
  {xs routes : Nat→List Nat} {h : Harvest F P} {i j : Nat}

def Harvest.restarted (h : Harvest F P) (u : Input F P) (routes : Nat→List Nat) :=
  stage u (post h routes) (reserve h.board) h.front.desk.s.origin (nextRoutes h routes)

structure Harvest.Restart (sc : Scalars P) (u : Input F P) (h : Harvest F P)
    (routes : Nat→List Nat) : Prop where
  contact : h.Contact sc u
  busy : h.Busy u
  words : NewWords sc u h routes
  basis : Basis (normalized u) u.rows h.board.B'
  exactB : (post h routes).B=h.board.B'
  drop : defect h.front.desk.shelf.B (graph u) =
    defect (h.restarted u routes).desk.shelf.B (graph u)+2
  present : Harvest.Present sc u (h.restarted u routes) (reserve h.board)
  roots : Roots sc u (h.restarted u routes)
  folios : Folios sc u (h.restarted u routes) (reserve h.board) (nextRoutes h routes)
  both : Double (post h routes) (reserve h.board)
  tour : Tour sc u (reserve h.board) (selector h) (rack h.board) (post h routes) (reserve h.board).cs.reverse

theorem Harvest.Contact.restart (a : h.Contact sc u) (busy : h.Busy u)
    (p : Folios sc u h.front h.ledger routes) : h.Restart sc u routes := by
  have words : NewWords sc u h routes := positionedWordsContact a busy p.indexed
  obtain ⟨st,free,root,eq,tour⟩ := Heritage.reenterContact a busy p.stored words
  refine ⟨a,busy,words,a.exact.1,eq,?_,⟨st,free,a.phase.even⟩,root,
    ⟨Corresponds.restart _ _ _,positionedReentryContact a busy p.stored p.indexed,
      Heritage.manifestContact a busy p.stored words⟩,Shielded.restoredContact a routes,tour⟩
  change defect h.board.B (graph u)=defect (post h routes).B (graph u)+2
  rw [eq]
  exact a.exact.2.1

theorem Harvest.Restart.finished (r : h.Restart sc u routes)
    (done : defect (h.restarted u routes).desk.shelf.B (graph u)=0) :
    u.right (h.result sc u) := by
  apply r.contact.correct
  rw [←r.exactB]
  exact done

def Harvest.signed (s : Frontline F P) (w : Books P) (xs : Nat→List Nat) (i j : Nat) :
    Harvest F P := ⟨s,w,signedNotes s.desk s.mark xs,i,j⟩

theorem SignedDiary.restart (d : SignedDiary u s w xs) (p : Harvest.Present sc u s w)
    (r : Roots sc u s) (f : Folios sc u s w routes)
    (hit : s.desk.meet=some (i,j)) (diff : s.desk.ancestorAt i≠s.desk.ancestorAt j) :
    (Harvest.signed s w xs i j).Restart sc u routes := by
  obtain ⟨paid,cards,busy⟩ := d.atMeet p.base hit
  have a : (Harvest.signed s w xs i j).Contact sc u :=
    ⟨p,cards,paid,hit,diff,r⟩
  exact a.restart busy f

#print axioms Harvest.Contact.restart
#print axioms Harvest.Restart.finished
#print axioms SignedDiary.restart
end PortChart.Exit
