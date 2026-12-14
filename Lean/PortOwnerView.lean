import PortChartEscrow
import PortRefreshPlan
/-! A live owner-name injection. Raw owner address j names its even representative 2*j, a genuine current axis of exactly that logical block. No renaming of the semantic calendar or billed chronology is performed. -/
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


structure View (a d : Desk F P) (ms ds : Nat→Option Nat) : Prop where
  shelf : d.shelf=a.shelf
  height : d.s.g.h=a.s.g.h
  roles : d.s.g.role=a.s.g.role
  side : d.s.g.pos=a.s.g.pos
  candidate : d.s.candidate=a.s.candidate
  active : ∀i∈a.shelf.axes,2*d.s.g.block i∈a.shelf.axes
  owns : ∀i∈a.shelf.axes,a.s.g.block (2*d.s.g.block i)=a.s.g.block i
  together : ∀i∈a.shelf.axes,∀j∈a.shelf.axes,
    a.s.g.block i=a.s.g.block j→d.s.g.block i=d.s.g.block j
  prev : ∀i∈a.shelf.axes,d.s.prev (d.s.g.block i)=a.s.prev (a.s.g.block i)
  gate : ∀i∈a.shelf.axes,d.s.gate (d.s.g.block i)=a.s.gate (a.s.g.block i)
  tags : ∀i∈a.shelf.axes,ds (d.s.g.block i)=ms (a.s.g.block i)
  anchors : ∀k j,ds k=some j→j∈a.shelf.axes ∧ d.s.g.block j=k

theorem View.same (e : View a d ms ds) (mi : i∈a.shelf.axes) (mj : j∈a.shelf.axes) :
    d.s.g.block i=d.s.g.block j ↔ a.s.g.block i=a.s.g.block j := by
  refine ⟨?_,e.together i mi j mj⟩
  intro h
  exact (e.owns _ mi).symm.trans ((congrArg (fun k=>a.s.g.block (2*k)) h).trans (e.owns _ mj))

theorem View.fixed (e : View a d ms ds) (mi : i∈a.shelf.axes) :
    d.s.g.block (2*d.s.g.block i)=d.s.g.block i :=
  e.together _ (e.active i mi) _ mi (e.owns i mi)

theorem View.small (e : View a d ms ds)
    (bound : ∀i∈a.shelf.axes,i<N) (mi : i∈a.shelf.axes) : 2*d.s.g.block i<N :=
  bound _ (e.active _ mi)

#print axioms View.same
#print axioms View.fixed

end PortOwnerView

