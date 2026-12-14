import PortOwnerNetwork
import PortOwnerReps
import PortAliasChart
/-! Bare real pairs and signed cut stalks always supply bounded live physical owners, independently of semantic names or the historical epoch counter. -/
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


open PortChart.Exit (Ports Plain graph)
open PortChart.Exit.Reopen (bud tip headKey marker block)
open PortChart.Exit.Compact (Indexed axis cut ledger)
open PortController (grand span)
open PortPivot (normalized)
open ParityBud (ends)

def Paired (w : Books P) := ∀k∈w.cs,∃j, w.link k=(2*j,2*j+1) ∨ w.link k=(2*j+1,2*j)
def picked (a : Desk F P) (ms : Nat→Option Nat) (i : Nat) :=
  ((ms (a.s.g.block i)).getD i)/2

theorem Paired.head (q : Paired w) (m : k∈w.cs)
    (use : i=(w.link k).1 ∨ i=(w.link k).2) :
    2*(i/2)=(w.link k).1 ∨ 2*(i/2)=(w.link k).2 := by
  obtain ⟨j,h⟩:=q _ m
  rcases h with e|e <;> rw [e] at use ⊢ <;> dsimp only at use ⊢ <;> omega

variable [Field F] [DecidableEq F]

theorem unit (net : Network u a ms w) (pt : Ports a ms w)
    (free : Plain u a ms) (gr : a.shelf.Grounded (normalized u) u.rows (ends (graph u)))
    (even : u.m%2=0) (q : Paired w) (mi : i∈a.shelf.axes) :
    2*(picked a ms i)∈a.shelf.axes ∧ a.s.g.block (2*(picked a ms i))=a.s.g.block i := by
  unfold picked
  cases h : ms (a.s.g.block i) with
  | none =>
    obtain ⟨e,me,all⟩:=free.tiny _ mi h
    obtain ⟨j,he⟩:=PortPivot.aligned even e me
    have yes:= (all i mi).mp rfl
    rw [he] at yes
    change i=2*j ∨ i=2*j+1 at yes
    have eq : 2*(i/2)=e.1 := by rw [he];change 2*(i/2)=2*j;omega
    have l:=(net.realAxes gr me).1
    change 2*(i/2)∈a.shelf.axes ∧ a.s.g.block (2*(i/2))=a.s.g.block i
    rw [eq]
    exact ⟨l,(all _ l).mpr (.inl rfl)⟩
  | some d =>
    obtain ⟨k,m,use,_⟩:=pt.top _ _ h
    have p:=net.axes m
    have t:=net.inner _ m
    have o:=(net.marks _ _ h).2.1
    change 2*(d/2)∈a.shelf.axes ∧ a.s.g.block (2*(d/2))=a.s.g.block i
    rcases q.head m use with e|e <;> rw [e]
    · exact ⟨p.1,by rcases use with rfl|rfl;exact o;exact t.trans o⟩
    · exact ⟨p.2,by rcases use with rfl|rfl;exact t.symm.trans o;exact o⟩

theorem choice (net : Network u a ms w) (pt : Ports a ms w)
    (free : Plain u a ms) (gr : a.shelf.Grounded (normalized u) u.rows (ends (graph u)))
    (even : u.m%2=0) (q : Paired w) : Reps a (picked a ms) := by
  refine ⟨fun _ h=>(unit net pt free gr even q h).1,fun _ h=>(unit net pt free gr even q h).2,?_⟩
  intro i mi j mj same
  unfold picked
  rw [same]
  cases h : ms (a.s.g.block j) with
  | some => rfl
  | none =>
    obtain ⟨e,me,all⟩:=free.tiny _ mj h
    have yi:=(all i mi).mp same
    have yj:=(all j mj).mp rfl
    obtain ⟨k,rfl⟩:=PortPivot.aligned even e me
    change i=2*k ∨ i=2*k+1 at yi
    change j=2*k ∨ j=2*k+1 at yj
    change i/2=j/2
    omega

#print axioms choice

end PortOwnerView

