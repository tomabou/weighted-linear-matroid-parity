import RebuildFamily
import SinglePortState
/-!
# The initial witness and arbitrary local histories, on the same run
The first local state is the *actual* output of ParityInvariantCarry.next.
For every legal sequence of elementary table edits, every surviving
waiting parent retains all of its local minors, including regularity,
endpoint signs/slots, full real pairs and the two gap identities.
-/
namespace SinglePortRun
open Lean.Grind ParityCode ParityBud ParityBridge ParityCollision
  ParityPeelPass ParitySource ParityInvariantPost ParityInvariantPrice
  ParityUnperturb ParityInvariantCarry
  SinglePortOldSlots SinglePortLines SinglePortInterior SinglePortReady
  SinglePortFootprint SinglePortState RebuildGeometry RebuildMove
  RebuildPrices RebuildLive RebuildHistory RebuildFamily
variable {F P Q : Type} [Field F] [DecidableEq F]
  [IntModule Q] [LE Q] [LT Q] [DecidableEq Q]
  {u : Input F P} {B B' : List Nat} {z : Collision u B B' Q}
  {g : Nat → Gate Nat}
  [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P} {π : Forget Q P}
  [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q]

/-- No post-pivot certificate, repeated state, local charge equalities
or endpoint-by-endpoint choices of output chart are arguments. 'Run'
requires structural Schur, BT2, placement and price conditions, and the
closure partition on a charge. Realization of those edits by the search
and by a finite RAM program is a separate obligation. -/
theorem all (tr : ParityInvariant.Trace u sc π z)
    (base : Basis (ParityPad.matrix u) u.rows B) (a : Prior z g)
    (sourceFree : ∀ J ∈ z.new, Normal z J)
    (routes : ∀ J ∈ z.new, ∀ v : Endpt (Line z J), ∃ L, Route z g J v L) :
    ∃ w : Follow u sc π z,
      let s := state tr w
      Feasible s.w s.cs s.M s.p ∧
      ∀ es b, Run s es b → ∀ J ∈ z.new, (∀ e ∈ es, protects s.w.S J e) →
      ∀ v : Endpt (Line z J), ∃ X Y, Live b J (orig v) X Y ∧
        RebuildMove.cost b.w (localKeys b.w b.cs J) (X++Y) b.p = 0 := by
  obtain ⟨w,valid,initial⟩ := start tr base a sourceFree routes
  refine ⟨w,valid,?_⟩
  intro es b r J hj protectedOrder v
  obtain ⟨X,Y,l,_⟩ := initial J hj v
  apply recurrent r protectedOrder ⟨X,Y,l⟩
  · exact fun k hk => z.slots.lam _ hk _ ((z.slots.select _).mp hj).1
  exact fun k hk nz _ low => coveredBelow tr.cuts (sourceFree _ hj) _ hk nz low

#print axioms all
end SinglePortRun
