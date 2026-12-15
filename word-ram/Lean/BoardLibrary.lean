import BoardReserve
import PortWordStock
/-! Per-cut BR4 records. Dormant blocks can become active after a
release; the chart only retains named exits, not arbitrary labels.
A parent and child may use different words for the same physical port. -/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ForestLine.Executable PortPivot
open ForestLine (Touch)
variable {F P : Type} [Field F] [IntModule P] [LE P]
  {sc : Scalars P} {u : Input F P} {s z : Frontline F P} {w : Books P}
  {i j k t b r d x y : Nat} {L : List Nat} {routes : Nat→List Nat}
  {storage : Nat→Nat→List Nat}
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
set_option linter.unusedSectionVars false


structure Volume (u : Input F P) (a : Desk F P) (w : Books P) (i b : Nat) (L : List Nat) : Prop where
  here : i∈L
  nd : (b::L).Nodup
  axis : L⊆a.shelf.axes
  group : ∀ j∈L,a.s.g.block j=a.s.g.block i
  real : ∀ e∈graph u,e.1∈b::L ↔ e.2∈b::L
  saved : ∀ k∈w.cs, ((w.link k).1∈b::L ↔ (w.link k).2∈b::L) ∧
    ∀ j∈b::L,w.sets k b=false → w.sets k j=true → (w.link k).1∈b::L
  only : ParityBR.Unique (w.wires a) (ParityBRUnique.holes L i)

structure Library (u : Input F P) (s : Frontline F P) (w : Books P)
    (routes : Nat→List Nat) (storage : Nat→Nat→List Nat) : Prop where
  stored : ∀ k∈w.cs, ∀ i∈routes k,
    Volume u s.desk w i (w.stalk k) (storage k i) ∧
    Occupies u w (w.stalk k :: storage k i) ∧ ∀x∈storage k i,w.sets k x=true
  member : ∀ i b, InPlay s.desk i → s.mark (s.desk.s.g.block i)=some b →
    i≠b → ∀ k∈w.cs,b=w.stalk k → i∈routes k

end PortChart.Exit
