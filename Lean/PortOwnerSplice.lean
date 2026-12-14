import PortOwnerShape
/-! When an arbitrary semantic block splits, only its former axes get new physical owners. All retained owners keep their numbers; every new representative belongs to the live descendant it names. -/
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


variable {raw : Nat→Nat} {b : Nat}

def splice (a : Desk F P) (old now : Nat→Nat) (b i : Nat) :=
  if a.s.g.block i=b then now i else old i

structure Change (a a₁ : Desk F P) (b : Nat) : Prop where
  subset : a₁.shelf.axes ⊆ a.shelf.axes
  remains : ∀i∈a.shelf.axes,a.s.g.block i≠b→i∈a₁.shelf.axes
  stable : ∀i∈a₁.shelf.axes,a.s.g.block i≠b→a₁.s.g.block i=a.s.g.block i
  separate : ∀i∈a₁.shelf.axes,a.s.g.block i=b→∀j∈a.shelf.axes,a₁.s.g.block i≠a.s.g.block j

theorem Change.zone (c : Change a a₁ b) (mi : i∈a₁.shelf.axes) (mj : j∈a₁.shelf.axes)
    (same : a₁.s.g.block i=a₁.s.g.block j) :
    a.s.g.block i=b ↔ a.s.g.block j=b := by
  constructor
  · intro x
    by_cases h : a.s.g.block j=b
    · exact h
    exact False.elim (c.separate i mi x j (c.subset mj) (same.trans (c.stable j mj h)))
  intro x
  by_cases h : a.s.g.block i=b
  · exact h
  exact False.elim (c.separate j mj x i (c.subset mi) (same.symm.trans (c.stable i mi h)))

theorem Change.rep (c : Change a a₁ b) (e : View a d ms ds) (mi : i∈a₁.shelf.axes)
    (outside : a.s.g.block i≠b) :
    2*d.s.g.block i∈a₁.shelf.axes ∧
    a₁.s.g.block (2*d.s.g.block i)=a₁.s.g.block i := by
  have h:=e.owns i (c.subset mi)
  have off : a.s.g.block (2*d.s.g.block i)≠b:=fun o=>outside (h.symm.trans o)
  have m:=c.remains _ (e.active i (c.subset mi)) off
  exact ⟨m,(c.stable _ m off).trans (h.trans (c.stable _ mi outside).symm)⟩

theorem Change.spliced (c : Change a a₁ b) (e : View a d ms ds) (p : Reps a₁ raw) :
    Reps a₁ (splice a d.s.g.block raw b) := by
  have point (i : Nat) (mi : i∈a₁.shelf.axes) :
      2*(splice a d.s.g.block raw b i)∈a₁.shelf.axes ∧
      a₁.s.g.block (2*(splice a d.s.g.block raw b i))=a₁.s.g.block i := by
    unfold splice
    split
    · exact ⟨p.active i mi,p.owns i mi⟩
    next no => exact c.rep e mi no
  refine ⟨fun i mi=>(point i mi).1,fun i mi=>(point i mi).2,?_⟩
  intro i mi j mj same
  unfold splice
  by_cases f : a.s.g.block i=b
  · rw [ite_eq_left f, ite_eq_left ((c.zone mi mj same).mp f),p.together _ mi _ mj same]
  have g : a.s.g.block j≠b:=fun h=>f ((c.zone mi mj same).mpr h)
  rw [ite_eq_right f,ite_eq_right g]
  exact e.together _ (c.subset mi) _ (c.subset mj)
    ((c.stable _ mi f).symm.trans (same.trans (c.stable _ mj g)))

theorem Change.untaken (c : Change a a₁ b) (e : View a d ms ds) (p : Reps a₁ raw)
    (mi : i∈a₁.shelf.axes) (inside : a.s.g.block i=b) (mj : j∈a.shelf.axes)
    (outside : a.s.g.block j≠b) :
    raw i≠d.s.g.block j := by
  intro same
  have h:=(c.zone (p.active _ mi) mi (p.owns _ mi)).mpr inside
  rw [same,e.owns _ mj] at h
  exact outside h

open PortChart.Exit (Ports Plain graph)
open PortPivot (normalized)
open ParityBud (ends)

theorem Change.view [Field F] [DecidableEq F] (c : Change a a₁ b) (e : View a d ms ds)
    (net : Network u a₁ ms₁ w) (pt : Ports a₁ ms₁ w) (free : Plain u a₁ ms₁)
    (gr : a₁.shelf.Grounded (normalized u) u.rows (ends (graph u))) (even : u.m%2=0)
    (q : Paired w) :
    let ρ:=splice a d.s.g.block (picked a₁ ms₁) b
    View a₁ (encode a₁ ρ) ms₁ (names a₁ ρ ms₁) :=
  (c.spliced e (choice net pt free gr even q)).view net

#print axioms Change.untaken
#print axioms Change.view

end PortOwnerView

