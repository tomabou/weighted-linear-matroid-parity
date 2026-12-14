import PortOwnerView
/-! Dormant logical header values need not be readable before a wake. The pointer and gate of every sender are still required exactly. -/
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


structure AwakeView (a d : Desk F P) (ms ds : Nat→Option Nat) : Prop where
  shelf : d.shelf=a.shelf
  height : d.s.g.h=a.s.g.h
  roles : d.s.g.role=a.s.g.role
  side : d.s.g.pos=a.s.g.pos
  candidate : d.s.candidate=a.s.candidate
  active : ∀i∈a.shelf.axes,2*d.s.g.block i∈a.shelf.axes
  owns : ∀i∈a.shelf.axes,a.s.g.block (2*d.s.g.block i)=a.s.g.block i
  together : ∀i∈a.shelf.axes,∀j∈a.shelf.axes,
    a.s.g.block i=a.s.g.block j→d.s.g.block i=d.s.g.block j
  prev : ∀i∈a.shelf.axes,a.s.g.role i=.plus→d.s.prev (d.s.g.block i)=a.s.prev (a.s.g.block i)
  gate : ∀i∈a.shelf.axes,a.s.g.role i=.plus→d.s.gate (d.s.g.block i)=a.s.gate (a.s.g.block i)
  tags : ∀i∈a.shelf.axes,ds (d.s.g.block i)=ms (a.s.g.block i)
  anchors : ∀k j,ds k=some j→j∈a.shelf.axes ∧ d.s.g.block j=k

theorem AwakeView.same (e : AwakeView a d ms ds) (mi : i∈a.shelf.axes) (mj : j∈a.shelf.axes) :
    d.s.g.block i=d.s.g.block j ↔ a.s.g.block i=a.s.g.block j := by
  refine ⟨?_,e.together i mi j mj⟩
  intro h
  exact (e.owns _ mi).symm.trans ((congrArg (fun k=>a.s.g.block (2*k)) h).trans (e.owns _ mj))

theorem AwakeView.fixed (e : AwakeView a d ms ds) (mi : i∈a.shelf.axes) :
    d.s.g.block (2*d.s.g.block i)=d.s.g.block i :=
  e.together _ (e.active i mi) _ mi (e.owns i mi)

theorem AwakeView.small (e : AwakeView a d ms ds)
    (bound : ∀i∈a.shelf.axes,i<N) (mi : i∈a.shelf.axes) : 2*d.s.g.block i<N :=
  bound _ (e.active _ mi)


theorem View.awake (e : View a d ms ds) : AwakeView a d ms ds :=
  ⟨e.shelf,e.height,e.roles,e.side,e.candidate,e.active,e.owns,e.together,
    fun i m _=>e.prev i m,fun i m _=>e.gate i m,e.tags,e.anchors⟩

theorem AwakeView.awakeAt (e : AwakeView a d ms ds) (mi : i∈a.shelf.axes)
    (mj : j∈a.shelf.axes) (on : a.s.g.role j=.plus) (same : a.s.g.block i=a.s.g.block j) :
    d.s.prev (d.s.g.block i)=a.s.prev (a.s.g.block i) ∧
    d.s.gate (d.s.g.block i)=a.s.gate (a.s.g.block i) := by
  rw [(e.same mi mj).mpr same,same]
  exact ⟨e.prev _ mj on,e.gate _ mj on⟩

#print axioms AwakeView.same
#print axioms AwakeView.fixed

end PortOwnerView

