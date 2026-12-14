import PortOwnerAwakeTick
import PortOwnerRelease
/-! Book-theoretic completion of an alias at unread headers. This desk is used only in equalities about logical slots; no tape theorem assumes that a dormant header holds its completed value. -/
namespace PortOwnerView
open Lean.Grind ParityCode ParityPrice ParityMachine
open ForestLine.Executable (Book Desk Frontline Shelf)
open PortChart.Exit (Books Network)
open PortBill (physical)
open TensorBlocks (Table)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {R N k i j l : Nat}
  {a d a₁ d₁ : Desk F P} {ms ds ms₁ ds₁ : Nat→Option Nat} {x y : Ctrl F P}
  {w v : Books P}


open PortChart.Exit (Ports Plain Station graph Topology)
open PortChart.Exit.Reopen (Shell bud tip headKey block marker cabin cabin_iff Top)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open PortChart.Exit.Station (forgetKey)
open ParityConnectGate (Below Laminar)
variable {V C p : Nat} {g g₁ : Shelf F} {s : Frontline F P}
variable [Field F] [DecidableEq F]

def ghost (a d : Desk F P) : Desk F P :=
  {d with s:={d.s with prev:=(fun j=>a.s.prev (a.s.g.block (2*j))), gate:=(fun j=>a.s.gate (a.s.g.block (2*j)))}}

theorem AwakeView.ghost (e : AwakeView a d ms ds) : View a (ghost a d) ms ds := by
  refine ⟨e.shelf,e.height,e.roles,e.side,e.candidate,e.active,e.owns,e.together,?_,?_,e.tags,e.anchors⟩
  · intro i m
    exact congrArg a.s.prev (e.owns i m)
  intro i m
  exact congrArg a.s.gate (e.owns i m)

theorem AwakeView.defined (e : AwakeView a d ms ds) (mi : i∈a.shelf.axes)
    (on : a.s.g.role i=.plus) :
    d.s.prev (d.s.g.block i)=(PortOwnerView.ghost a d).s.prev (d.s.g.block i) ∧
    d.s.gate (d.s.g.block i)=(PortOwnerView.ghost a d).s.gate (d.s.g.block i) :=
  ⟨(e.prev i mi on).trans (e.ghost.prev i mi).symm,(e.gate i mi on).trans (e.ghost.gate i mi).symm⟩

def written (a : Desk F P) (block : Nat→Nat) (prev : Nat→Option Nat) (gate : Nat→Nat) :=
  {a with s:={a.s with g:={a.s.g with block:=block},prev:=prev,gate:=gate}}

theorem View.written (e : View a d ms ds) {raw : Nat→Nat} {prev : Nat→Option Nat} {gate : Nat→Nat}
    (b : ∀i∈a.shelf.axes, raw i=d.s.g.block i)
    (active : ∀i∈a.shelf.axes,a.s.g.role i=.plus→
      prev (raw i)=a.s.prev (a.s.g.block i) ∧ gate (raw i)=a.s.gate (a.s.g.block i)) :
    AwakeView a (PortOwnerView.written a raw prev gate) ms ds := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_,?_,?_,fun i m on=>(active i m on).1,
     fun i m on=>(active i m on).2,?_,?_⟩
  · intro i m
    change 2*raw i∈_
    rw [b i m]
    exact e.active i m
  · intro i m
    change a.s.g.block (2*raw i)=_
    rw [b i m]
    exact e.owns i m
  · intro i m j n eq
    exact (b i m).trans ((e.together i m j n eq).trans (b j n).symm)
  · intro i m
    exact (congrArg ds (b i m)).trans (e.tags i m)
  intro k j p
  obtain ⟨mj,u⟩:=e.anchors _ _ p
  exact ⟨mj,(b j mj).trans u⟩

#print axioms AwakeView.ghost
#print axioms View.written

end PortOwnerView

