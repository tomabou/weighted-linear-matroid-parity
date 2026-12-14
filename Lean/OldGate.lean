import TicketPivot
import QuadTicket
import FreshGate
import RouteDual

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
When the immediate blossom is untouched, its existing gate is retained
in its original orientation. Every other requested key gets fresh names.
Extending cuts away from the axis does not change the old secure pivot
or its price equality.
-/
namespace OldGate
open Lean.Grind ParityCode ParityBud ParityExplore ParityConnectGate ParityPeelPass
  ImmReady ImmBuild

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P]
  [DecidableEq P] [DecidableLE P] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P] {u : Input F P} {sc : Scalars P}
  (w : Packet.Ticket u sc)

def key := ImmData.gate w.z / 2
abbrev cuts := FreshGate.ext (axis w.p) w.p.dual.S

theorem axisR : row u w.t (ImmData.parent w.z) ∈ axis w.p := by
  rw [QuadTicket.axes,row]
  split <;> simp

theorem axisC : col u w.t (ImmData.parent w.z) ∈ axis w.p := by
  rw [QuadTicket.axes,col]
  split <;> simp

theorem insideT : cuts w (key w) (T u) = true := by
  rw [cuts,FreshGate.onAxis _ _ ((QuadTicket.axes w _).mpr (.inr (.inr rfl))),w.hit.members]
  simp [key,ImmDual.sets,ImmDual.inside]

theorem outsideD : cuts w (key w) (D u) = false := by
  rw [cuts,FreshGate.onAxis _ _ ((QuadTicket.axes w _).mpr (.inr (.inl rfl))),w.hit.members]
  exact ImmStatic.bare u (ready u sc w.h.1 w.h.2.2.2 w.m) _ List.mem_cons_self
    _ List.mem_cons_self

def retained : Gate Nat :=
  ⟨row u w.t (ImmData.parent w.z),col u w.t (ImmData.parent w.z),
    decide (ImmData.parent w.z ∈ w.t.B),
    (if ImmData.parent w.z ∈ w.t.B then cuts w (key w) else fun i => !cuts w (key w) i),
    by unfold row; split <;> simp [insideT,outsideD],
    by unfold col; split <;> simp [insideT,outsideD]⟩

def gate (k : Nat) :=
  if k = key w then retained w else FreshGate.door (axis w.p) w.p.dual.S k

theorem rows : [(gate w (key w)).row] = w.p.D := by
  rw [gate,if_pos rfl]
  exact w.hit.rowSlot.symm

theorem cols : [(gate w (key w)).col] = w.p.E := by
  rw [gate,if_pos rfl]
  exact w.hit.colSlot.symm

theorem map {ks : List Nat} (h : key w ∉ ks) :
    ks.map (gate w) = ks.map (FreshGate.door (axis w.p) w.p.dual.S) :=
  List.map_congr_left (fun k m => if_neg (fun (e : k = key w) => h (e ▸ m)))

theorem ports (k : Nat) (hk : k ∈ w.p.dual.cs) :
    Ports (cuts w) w.p.dual.cs (gate w) k := by
  by_cases e : k = key w
  · subst k
    refine ⟨hk,?_,?_⟩
    · intro i
      rw [gate,if_pos rfl]
      simp only [inside,retained]
      by_cases e : ImmData.parent w.z ∈ w.t.B <;> simp [e]
    · intro l hl ne
      rw [gate,if_pos rfl]
      change cuts w l (row u w.t (ImmData.parent w.z)) =
        cuts w l (col u w.t (ImmData.parent w.z))
      rw [cuts,FreshGate.onAxis _ _ (axisR w),FreshGate.onAxis _ _ (axisC w),w.hit.members]
      rw [w.hit.cuts] at hl
      exact Classical.byContradiction (fun h => ne
        ((ImmStatic.dummy u (ready u sc w.h.1 w.h.2.2.2 w.m)
          l hl _ List.mem_cons_self).mp h))
  refine ⟨hk,?_,?_⟩
  · rw [gate,if_neg e]
    exact (FreshGate.ports (axis w.p) w.p.dual.S hk).same
  · rw [gate,if_neg e]
    exact (FreshGate.ports (axis w.p) w.p.dual.S hk).other

theorem inBoth {i : Nat} (hi : i = ImmData.gate w.z ∨ i = ImmData.child w.z) :
    cuts w (key w) i = true := by
  have d := ImmData.actual u sc w.h.1 w.h.2.2.2 w.m
  have ax : i ∈ axis w.p := (QuadTicket.axes w _).mpr
    (.inl (hi.elim (fun e => e.symm ▸ d.memG) (fun e => e.symm ▸ d.memA)))
  rw [cuts,FreshGate.onAxis _ _ ax,w.hit.members]
  simp [key,ImmDual.sets,ImmDual.inside,hi]

theorem secure : Secure w.p.M (gate w (key w)) := by
  rw [gate,if_pos rfl]
  refine ⟨TicketPivot.pivot w,?_⟩
  by_cases h : ImmData.parent w.z ∈ w.t.B
  · simp only [retained,h,↓reduceIte,decide_true]
    intro j hj ne
    simp only [h,↓reduceIte,row,col] at hj ne ⊢
    apply Classical.byContradiction
    intro nz
    have hit := (TicketPivot.contact w).2.1 j nz
    have e := inBoth w (Or.imp_right (fun a => a.resolve_right ne) hit)
    rw [e] at hj
    contradiction
  · simp only [retained,h,↓reduceIte,decide_false,Bool.false_eq_true]
    intro i hi ne
    simp only [h,↓reduceIte,row,col] at hi ne ⊢
    apply Classical.byContradiction
    intro nz
    have hit := (TicketPivot.contact w).2.2 i nz
    have e := inBoth w (Or.imp_right (fun a => a.resolve_right ne) hit)
    simp [e] at hi

theorem df3 : sep (cuts w) w.p.dual.q w.p.dual.cs
    (gate w (key w)).row (gate w (key w)).col =
    w.p.dual.h (gate w (key w)).row + w.p.dual.h (gate w (key w)).col := by
  rw [gate,if_pos rfl]
  have same : RouteDual.Agree w.p (cuts w) := fun k _ _ m => FreshGate.onAxis _ k m
  exact (RouteDual.distance same (axisR w) (axisC w)).trans (TicketPivot.df3 w)

#print axioms axisR
#print axioms axisC
#print axioms insideT
#print axioms outsideD
#print axioms rows
#print axioms cols
#print axioms map
#print axioms ports
#print axioms inBoth
#print axioms secure
#print axioms df3
end OldGate
