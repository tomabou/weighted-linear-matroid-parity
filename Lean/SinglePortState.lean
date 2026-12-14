import SinglePortFootprint
import RebuildLive
/-! The initial local state is constructed on the actual v0.3 output.
No feasibility or witness is assumed on that output. -/
namespace SinglePortState
open Lean.Grind ParityCode ParityBud ParityBridge ParityCollision
  ParityInvariantRequest ParityPeelPass ParitySource ParityInvariantPost
  ParityInvariantPrice ParityInvariantCuts ParityUnperturb ParityInvariantCarry
  SinglePortOldSlots SinglePortLines SinglePortInterior SinglePortReady SinglePortFootprint
  RebuildGeometry RebuildMove RebuildPrices RebuildLive
variable {F P Q : Type} [Field F] [DecidableEq F]
  [IntModule Q] [LE Q] [LT Q] [DecidableEq Q]
  {u : Input F P} {B B' : List Nat} {z : Collision u B B' Q}
  {g : Nat → Gate Nat} {J : Nat} {L X Y : List Nat}
  {v : Endpt (Line z J)}
  [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P} {π : Forget Q P}

def state (tr : ParityInvariant.Trace u sc π z) (w : Follow u sc π z) : State F Q where
  w := world z (summary tr.ledger).1 tr.cuts
  cs := z.dual.cs
  M := ParityInvariantNext.table w.toFollow
  p := ⟨post z w.h,z.dual.q⟩
  nd := tr.cuts.nd
  keys := stored z

variable (tr : ParityInvariant.Trace u sc π z) (w : Follow u sc π z)

theorem valid : Feasible (state tr w).w (state tr w).cs (state tr w).M (state tr w).p := by
  refine ⟨(state tr w).keys,(state tr w).nd,?_,z.dual.nonneg,w.df2,w.df3⟩
  intro i j nz
  obtain ⟨left,right⟩ := w.support i j nz
  have perm := arranged (z:=z) (summary tr.ledger).1
  exact ⟨perm.mem_iff.mp (List.mem_append_left _ left),perm.mem_iff.mp (List.mem_append_right _ right)⟩

theorem live (r : Ready z (state tr w).M w.h J v X Y) (hj : J ∈ z.new) :
    Live (state tr w) J (orig v) X Y := by
  refine ⟨⟨footprint (summary tr.ledger).1 tr.cuts hj r,r.determinant,r.balanced⟩,?_⟩
  exact fun _ hk => r.slots _ (indexed z hk).1

variable [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q]

/-- Initialization of both the global dual conditions and every simultaneous
movable oriented witness, before the first local search or Graft.
The quantification is over actual labels and the original Follow. -/
theorem start (base : Basis (ParityPad.matrix u) u.rows B) (a : Prior z g)
    (sourceFree : ∀ J ∈ z.new, Normal z J)
    (routes : ∀ J ∈ z.new, ∀ v : Endpt (Line z J), ∃ L, Route z g J v L) :
    ∃ w : Follow u sc π z,
      let s := state tr w
      Feasible s.w s.cs s.M s.p ∧
      ∀ J ∈ z.new, ∀ v : Endpt (Line z J), ∃ X Y,
        Live s J (orig v) X Y ∧ RebuildMove.cost s.w (localKeys s.w s.cs J) (X++Y) s.p = 0 := by
  obtain ⟨w,all⟩ := initialized tr base a sourceFree routes
  refine ⟨w,valid tr w,?_⟩
  intro J hj v
  obtain ⟨X,Y,r,_,zero⟩ := all J hj v
  exact ⟨X,Y,live tr w r hj,zero⟩

#print axioms valid
#print axioms live
#print axioms start
end SinglePortState
