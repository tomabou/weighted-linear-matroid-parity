import ForestTurnCatalogue
import ForestDeskMasked
import ForestDeskFuel
import ForestGrounded
import ParityInsertFlow
import ParityFinite

/-!
# Same-price row or column swing at a reversed direct parent collision

The donor is the outgoing bud d. The target is the old entrance g.
In contrast to a strictly positive scheduled projection, this update
need not preserve all tight contacts. It clears r-g and reroutes
d's old children to g when the two gates were disjoint before.
-/
namespace ForestLine.Executable.Desk
open Lean.Grind ParityCode ParityPrice ParityGuard ParityProjection ParityClipGraft
  ParityUnits
variable {F P : Type} {a : Desk F P} {i j d r : Nat}

def operation (a : Desk F P) (d r : Nat) := create a.s.g d r (a.s.entry d)

variable [Field F]

def swing (a : Desk F P) (d r : Nat) : Desk F P :=
  let e := a.operation d r
  ⟨{a.shelf with
    M := perform a.shelf.M e
    K := ParityInsertFlow.nextK a.shelf.M a.shelf.K a.shelf.E e},
    a.s.reorient d⟩

theorem swingSide (o : a.Oriented) (d r : Nat) : (a.swing d r).Oriented := o

theorem swingKeep (hi : i ≠ a.s.entry d) (hj : j ≠ a.s.entry d) :
    (a.swing d r).shelf.M i j = a.shelf.M i j := by
  change perform a.shelf.M (a.operation d r) i j = _
  cases h : a.s.g.pos d <;>
    simp only [perform,operation,create,h,Bool.false_eq_true,↓reduceIte,turn,col,ite_eq_right hi,ite_eq_right hj]

theorem swingTouch (hi : i ≠ a.s.entry d) (hj : j ≠ a.s.entry d)
    (h : Touch a.shelf.M i j) : Touch (a.swing d r).shelf.M i j := by
  unfold Touch
  rw [swingKeep hi hj,swingKeep hj hi]
  exact h

theorem receiveZero (M : Nat → Nat → F) (e : Op Nat)
    (arr : M e.r e.d ≠ 0) (old : M e.r e.y ≠ 0)
    (send : M i e.d ≠ 0) (empty : M i e.y = 0) :
    col M e i e.y ≠ 0 := by
  rw [col,ite_eq_left rfl,empty,Field.div_eq_mul_inv]
  have inv := Field.mul_inv_cancel arr
  have x := Field.mul_inv_cancel old
  have y := Field.mul_inv_cancel send
  grind

variable [IntModule P] [LE P] {sc : Scalars P}
  (v : a.LiveState sc) (o : a.Oriented)
  (t : a.s.Turning sc d r) (hit : Touch a.shelf.M r d)
include t

theorem swingFeasible (v : a.LiveState sc) :
    Feasible (a.swing d r).s.g (a.swing d r).shelf.M := by
  intro i j out nz
  change Outside a.s.g i j at out
  change 0 ≤ a.s.g.h i + a.s.g.h j
  change perform a.shelf.M (a.operation d r) i j ≠ 0 at nz
  by_cases ok : perform a.shelf.M (a.operation d r) i j = a.shelf.M i j
  · exact v.dual _ _ out (ok ▸ nz)
  have same := t.marked.2
  have eq := t.equal
  cases h : a.s.g.pos d <;>
    simp only [perform,operation,create,h,Bool.false_eq_true,↓reduceIte] at ok
  · obtain ⟨e,nd⟩ := donor _ _ ok
    change j = a.s.entry d at e
    rw [e,eq]
    exact v.dual _ d (fun b => out (b.trans (same.symm.trans (congrArg _ e.symm)))) nd
  obtain ⟨e,nd⟩ := donor (turn a.shelf.M)
    (create a.s.g d r (a.s.entry d)) (i:=j) (j:=i) ok
  change i = a.s.entry d at e
  rw [e,eq]
  exact v.dual d _ (fun b => out ((congrArg _ e).trans (same.trans b))) nd

include v o hit

theorem swingFront :
    Front a.s.g a.shelf.axes (a.swing d r).shelf.M := by
  have fr := o.front v.sparse
  have p := (outgoing (i:=a.s.entry d) (s:=a.s) fr hit).1
  have edge := v.links _ _ t.sends t.parent
  have q := (aimed (s:=a.s) fr p edge).1
  exact transfer (e:=a.operation d r) fr q (v.bound _ t.marked.1) t.marked.2.symm

theorem swingSparse : (a.swing d r).shelf.Sparse := by
  have on : ParityFinite.Support a.shelf.axes a.shelf.M := by
    intro i j nz
    obtain ⟨x,y⟩ := v.sparse.2 i j nz
    exact ⟨List.mem_append_left _ x,List.mem_append_right _ y⟩
  refine ⟨v.sparse.1,?_⟩
  intro i j nz
  obtain ⟨m,n⟩ := ParityFinite.one on (a.operation d r) _ _ nz
  obtain ⟨x,y,_⟩ := swingFront v o t hit _ _ nz
  exact ⟨(List.mem_append.mp m).resolve_right (fun q => by rw [o.2 i q] at x; contradiction),
         (List.mem_append.mp n).resolve_left (fun q => by rw [o.1 j q] at y; contradiction)⟩

theorem swingCleared : ¬ Touch (a.swing d r).shelf.M r (a.s.entry d) := by
  intro z
  obtain ⟨p,q⟩ := outgoing (i:=a.s.entry d) (s:=a.s) (o.front v.sparse) hit
  have nz := (aimed (s:=a.s) (swingFront v o t hit) p z).2
  change perform a.shelf.M (a.operation d r) _ _ ≠ 0 at nz
  cases h : a.s.g.pos d <;>
    simp only [parent,create,incoming,h,Bool.false_eq_true,↓reduceIte,operation,perform] at nz q
  · exact nz (clears a.shelf.M (a.operation d r) q)
  exact nz (clears (turn a.shelf.M) (a.operation d r) q)

theorem swingDivert (child : Touch a.shelf.M i d)
    (dis : ¬ Touch a.shelf.M i (a.s.entry d)) :
    Touch (a.swing d r).shelf.M i (a.s.entry d) := by
  have fr := o.front v.sparse
  obtain ⟨p,q⟩ := outgoing (i:=a.s.entry d) (s:=a.s) fr hit
  have c := (outgoing (i:=a.s.entry d) (s:=a.s) fr child).2
  have z : Touch a.shelf.M r (a.s.entry d) := v.links _ _ t.sends t.parent
  have prev := (aimed (s:=a.s) fr p z).2
  cases h : a.s.g.pos d <;>
    simp only [parent,create,incoming,h,Bool.false_eq_true,↓reduceIte] at q c prev
  · apply Or.inl
    change perform a.shelf.M (a.operation d r) _ _ ≠ _
    rw [perform,ite_eq_right (show ¬(a.operation d r).row = true from by simp [operation,create,h])]
    exact receiveZero _ _ q prev c (Classical.byContradiction (fun n => dis (.inl n)))
  apply Or.inr
  change perform a.shelf.M (a.operation d r) _ _ ≠ _
  rw [perform,ite_eq_left (show (a.operation d r).row = true from h)]
  exact receiveZero (i:=i) (turn a.shelf.M) (a.operation d r) q prev c
    (Classical.byContradiction (fun n => dis (.inr n)))

#print axioms swingSide
#print axioms swingKeep
#print axioms swingTouch
#print axioms receiveZero
#print axioms swingFeasible
#print axioms swingFront
#print axioms swingSparse
#print axioms swingCleared
#print axioms swingDivert
end ForestLine.Executable.Desk
