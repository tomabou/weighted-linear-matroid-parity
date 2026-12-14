import PortOwnerView
/-! Representatives of the currently live owner classes. Dead slots impose no constraint on role, predecessor or gate, except that idle marker cells are empty. -/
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


structure Reps (a : Desk F P) (raw : Nat→Nat) : Prop where
  active : ∀i∈a.shelf.axes,2*raw i∈a.shelf.axes
  owns : ∀i∈a.shelf.axes,a.s.g.block (2*raw i)=a.s.g.block i
  together : ∀i∈a.shelf.axes,∀j∈a.shelf.axes,a.s.g.block i=a.s.g.block j→raw i=raw j

variable {raw : Nat→Nat}
theorem View.reps (v : View a d ms ds) : Reps a d.s.g.block := ⟨v.active,v.owns,v.together⟩

theorem Reps.same (b : Reps a raw) (mi : i∈a.shelf.axes) (mj : j∈a.shelf.axes) :
    raw i=raw j ↔ a.s.g.block i=a.s.g.block j := by
  refine ⟨?_,b.together _ mi _ mj⟩
  intro h
  exact (b.owns _ mi).symm.trans ((congrArg (fun k=>a.s.g.block (2*k)) h).trans (b.owns _ mj))

theorem Reps.fixed (b : Reps a raw) (mi : i∈a.shelf.axes) : raw (2*raw i)=raw i :=
  b.together _ (b.active _ mi) _ mi (b.owns _ mi)

def names (a : Desk F P) (raw : Nat→Nat) (ms : Nat→Option Nat) (j : Nat) : Option Nat :=
  if 2*j∈a.shelf.axes ∧ raw (2*j)=j then ms (a.s.g.block (2*j)) else none

def encode (a : Desk F P) (raw : Nat→Nat) : Desk F P :=
  {a with s:={a.s with g:={a.s.g with block:=raw},prev:=fun j=>a.s.prev (a.s.g.block (2*j)),gate:=fun j=>a.s.gate (a.s.g.block (2*j))}}

theorem Reps.tag (b : Reps a raw) (mi : i∈a.shelf.axes) :
    names a raw ms (raw i)=ms (a.s.g.block i) := by
  rw [names,ite_eq_left ⟨b.active _ mi,b.fixed mi⟩,b.owns _ mi]

theorem Reps.view (b : Reps a raw) (net : Network u a ms w) :
    View a (encode a raw) ms (names a raw ms) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,b.active,b.owns,b.together,
     fun i h=>congrArg a.s.prev (b.owns _ h),fun i h=>congrArg a.s.gate (b.owns _ h),
     fun i h=>b.tag h,?_⟩
  intro k j mark
  unfold names at mark
  split at mark
  next t =>
    obtain ⟨mi,o,_⟩:=net.marks _ _ mark
    exact ⟨mi,(b.together _ mi _ t.1 o).trans t.2⟩
  contradiction

theorem View.canonical (e : View a d ms ds) : ds=names a d.s.g.block ms := by
  funext k
  by_cases use : 2*k∈a.shelf.axes ∧ d.s.g.block (2*k)=k
  · exact (congrArg ds use.2.symm).trans ((e.tags _ use.1).trans (ite_eq_left use).symm)
  rw [names,ite_eq_right use]
  cases h : ds k with
  | none => rfl
  | some i =>
    obtain ⟨m,q⟩:=e.anchors _ _ h
    exact False.elim (use (q ▸ And.intro (e.active _ m) (e.fixed m)))

#print axioms Reps.view
#print axioms View.canonical

end PortOwnerView

