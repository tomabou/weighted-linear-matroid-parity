import PortOwnerCursor
import PortOwnerStack
/-! A physical row transaction modifies precisely one named row and the crown tape. Push rolls up the old top labels; pop discloses exactly the direct children. -/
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

open Machine (nextRow nextCrown)
variable {add : Bool} {xs : List Nat} {z : Ctrl F P}

def core (i : Nat) := i<10 ∨ 24≤i ∧ i≤27 ∨ 49≤i

structure Edit (x y : Ctrl F P) (add : Bool) (N V : Nat) (w : Books P) (k : Nat) : Prop where
  keep : ∀i,core i→(i<layer V N (w.link k).1 ∨ layer V N (w.link k).1+N≤i)→
    (i<crowns V N ∨ crowns V N+N≤i)→y.index i=x.index i
  table : ∀i<N,y.index (layer V N (w.link k).1+i)=
    nextRow add (w.sets k i).toNat (x.index (layer V N (w.link k).1+i)) (x.index (crowns V N+i))
  current : ∀i<N,y.index (crowns V N+i)=
    nextCrown add (w.sets k i).toNat (x.index (layer V N (w.link k).1+i))
      (x.index (crowns V N+i)) (1+i) (1+bud w k)
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem layer.apart (ne : j≠k) (V N : Nat) (hi : i<N) :
    layer V N j+i<layer V N k ∨ layer V N k+N≤layer V N j+i := by
  unfold layer
  rcases Nat.lt_or_gt_of_ne ne with lt|gt
  · have h:=Nat.mul_le_mul_left N lt
    rw [Nat.mul_succ] at h
    omega
  have h:=Nat.mul_le_mul_left N gt
  rw [Nat.mul_succ] at h
  omega

omit [Field F] [DecidableEq F] in
theorem Edit.base (a : Edit x y add N V w k) (b : Base x N R V)
    (lo : 49≤index R N) (gap : index R N+2≤V) (hi : (w.link k).1<N) :
    Base y N R V := by
  have h:=layer.high hi V
  have e:=layer.low V N (w.link k).1
  refine ⟨(a.keep _ (Or.inr (.inr lo)) (by omega) (by unfold crowns;omega)).trans b.start,?_⟩
  intro i m
  rw [a.keep _ (by unfold core;omega) (by omega) (by unfold crowns;omega),b.rows i m]

omit [Field F] [DecidableEq F] in
theorem Edit.door (a : Edit x y add N V w k)
    (lo : 49≤index R N) (gap : index R N+2≤V) :
    y.index (index R N+1)=x.index (index R N+1) := by
  have e:=layer.low V N (w.link k).1
  apply a.keep _ (by unfold core;omega) (by omega) (by unfold crowns atlas;omega)

theorem Edit.earlier (a : Edit x y add N V w k) (h : Shell u g w)
    (mk : k∈w.cs) (mj : j∈w.cs) (ne : j≠k)
    (lo : 49≤V) (hi : (w.link j).1<N) (m : i<N) :
    y.index (layer V N (w.link j).1+i)=x.index (layer V N (w.link j).1+i) := by
  have u:=layer.high hi V
  have e:=layer.low V N (w.link j).1
  have nz : (w.link j).1≠(w.link k).1 := fun p=>ne (disjoint h mj mk (.inl (.inl p)))
  exact a.keep _ (by unfold core;omega) (layer.apart nz V N m) (by unfold crowns;omega)

omit [Field F] [DecidableEq F] in
theorem pushed (w : Books P) (k i : Nat) (xs : List Nat) (old : Nat) :
    nextCrown true (w.sets k i).toNat old (crown w xs i) (1+i) (1+bud w k)=
      crown w (k::xs) i := by
  by_cases h : i=bud w k
  · simp [nextCrown,crown,first,List.find?,cabin,h,code]
  cases e : w.sets k i <;>
    simp [nextCrown,crown,first,List.find?,cabin,h,e,code]

theorem Stack.push (p : Stack x N R V w xs) (a : Edit x y true N V w k)
    (h : Shell u g w) (mk : k∈w.cs) (sub : xs⊆w.cs) (fresh : k∉xs)
    (lo : 49≤index R N) (gap : index R N+2≤V) (hi : ∀j∈w.cs,(w.link j).1<N) :
    Stack y N R V w (k::xs) := by
  refine ⟨a.base p.toBase lo gap (hi _ mk),(a.door lo gap).trans p.door,?_,?_⟩
  · intro i m
    rw [a.current i m,p.tips i m,pushed]
  intro ys j zs part i m
  cases ys with
  | nil =>
    obtain ⟨rfl,rfl⟩:=List.cons.inj part
    rw [a.table i m,p.tips i m]
    cases e : w.sets k i <;>simp [nextRow,seen,e]
  | cons b ys =>
    have e:= (List.cons.inj part).2
    have mem : j∈xs:=by rw [e];simp
    have dif : j≠k:=by intro u;exact fresh (u ▸ mem)
    rw [a.earlier h mk (sub mem) dif (by omega) (hi _ (sub mem)) m,p.rowsAt ys j zs e i m]

#print axioms Stack.push

end PortOwnerView

