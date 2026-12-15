import StencilDotRead
import StencilModel

/-! A sparse cell query plus the full buffered rank dot product.
Six resolved scalar addresses and two stream pointers are the ABI;
no queried value or rank update is supplied as advice. The routine
does not write any input allocation. -/
namespace StencilCellRead
open Lean.Grind StencilCode ParityMachine ParityCode ParityRectRun
open RollCode (Tape pack setI setF)
open StencilModel
open FiveStore (Store)

def head : List Atom :=
  [.set 11 1,.set 12 2,.mul 13 14,.store 11 15,.mul 13 16,.store 12 17,
    .mul 18 12,.store 11 11]
def cmd := block head ;;ₜ StencilDotRead.cmd
def cost (w : Nat) := StencilDotRead.cost w + 8

structure Pointers {F : Type} [Field F] (x : Tape F) (s : Store F) (i j : Nat) : Prop where
  all : ∀ k, 13≤k → k≤18 → 3≤x.ix k
  weightLeft : x.mem (x.ix 13)=wt s.left i
  leftSelected : x.mem (x.ix 14)=s.base (src s.left i) j
  base : x.mem (x.ix 15)=s.base i j
  bothSelected : x.mem (x.ix 16)=s.base (src s.left i) (src s.right j)
  rightSelected : x.mem (x.ix 17)=s.base i (src s.right j)
  weightRight : x.mem (x.ix 18)=wt s.right j

variable {F : Type} [Field F] [DecidableEq F] {x : Tape F} {s : Store F}
  {i j w : Nat} {right : Nat → Nat}

omit [DecidableEq F] in
theorem head_memory (k : Nat) (h : 3≤k) : (after x head).mem k=x.mem k := by
  simp only [head,after,act,setI,setF,put,Nat.reduceEqDiff,ite_true,ite_false,
    show k≠0 by omega,show k≠1 by omega,show k≠2 by omega]

omit [DecidableEq F] in
theorem head_index {k : Nat} (a : k≠11) (b : k≠12) : (after x head).ix k=x.ix k := by
  simp only [head,after,act,setI,setF,put,Nat.reduceEqDiff,ite_true,ite_false,a,b]

omit [DecidableEq F] in
theorem head_result (p : Pointers x s i j) : (after x head).mem 1=FiveStore.sparse s i j := by
  have safe (k : Nat) (a : 13≤k) (b : k≤18) :
      x.ix k ≠ 0 ∧ x.ix k ≠ 1 ∧ x.ix k ≠ 2 := by
    have e := p.all k a b
    omega
  have a := safe 13 (by decide) (by decide)
  have b := safe 14 (by decide) (by decide)
  have c := safe 15 (by decide) (by decide)
  have d := safe 16 (by decide) (by decide)
  have e := safe 17 (by decide) (by decide)
  have f := safe 18 (by decide) (by decide)
  rw [←right s i j]
  simp only [head,after,act,setI,setF,put,Nat.reduceEqDiff,ite_true,ite_false,
    a.1,a.2.1,c.1,d.1,d.2.1,
    e.1,e.2.1,f.1,f.2.1,f.2.2,p.weightLeft,p.leftSelected,p.base,
    p.bothSelected,p.rightSelected,p.weightRight,cache]
  grind

omit [DecidableEq F] in
theorem sum_eq (s : Store F) (i j w : Nat) :
    StencilDotRead.sum (fun k => (StencilFactors.arrays s (false,i,k))*
      StencilFactors.arrays s (true,k,j)) w = TensorBlocks.product w (StencilFactors.arrays s) (i,j) := by
  induction w with
  | zero => rfl
  | succ k ih =>
    rw [StencilDotRead.sum,ih,TensorBlocks.product,TensorBlocks.product,List.range_succ,
      ParityBridge.lin_append,ParityBridge.cons_lin]
    change _ = _ + (_ + 0)
    rw [Semiring.add_zero]

def lhs (s : Store F) (i : Nat) (k : Nat) := StencilFactors.arrays s (false,i,k)
def rhs (s : Store F) (j : Nat) (k : Nat) := StencilFactors.arrays s (true,k,j)

omit [DecidableEq F] in
theorem seeded (p : StencilDotRead.Input x w (lhs s i) (rhs s j) right)
    (ll : 3≤x.ix 7) : StencilDotRead.Input (after x head) w (lhs s i) (rhs s j) right := by
  have l : (after x head).ix 7=x.ix 7 := head_index (by decide) (by decide)
  refine ⟨by rw [head_index (by decide : 8≠11) (by decide : 8≠12),p.start],
    by rw [head_index (by decide : 9≠11) (by decide : 9≠12),p.cap],
    by rw [l];omega,p.rightSafe,?_,?_,?_⟩
  · intro k lt
    have b := p.rightSafe k lt
    rw [head_index (by omega) (by omega),p.next k lt]
  · intro k lt
    rw [l,head_memory _ (by omega),p.left k lt]
  · intro k lt
    have b := p.rightSafe k lt
    rw [head_memory _ (by omega),p.value k lt]

theorem execute (p : Pointers x s i j)
    (r : StencilDotRead.Input x w (lhs s i) (rhs s j) right)
    (ll : 3≤x.ix 7) (fit : FiveStore.width s≤w) :
    ∃ y, Runs cmd x y (cost w) ∧ y.mem 1=FiveStore.eval s i j ∧
      (∀ a, a<7 ∨ 12<a → y.ix a=x.ix a) ∧ ∀ a, 3≤a → y.mem a=x.mem a := by
  obtain ⟨y,g,h⟩ := StencilDotRead.execute (seeded r ll)
  refine ⟨y,((straight x head).seq g).mono (by simp [head,cost];omega),?_,?_,?_⟩
  · rw [h.result,head_result p]
    change FiveStore.sparse s i j + StencilDotRead.sum _ w = _
    rw [show StencilDotRead.sum (fun k => lhs s i k * rhs s j k) w =
      TensorBlocks.product w (StencilFactors.arrays s) (i,j) from sum_eq s i j w,
      StencilFactors.value s fit]
    rfl
  · intro a ha
    exact (h.addresses a (by omega)).trans (head_index (by omega) (by omega))
  · intro a ha
    exact (h.memory a (by omega)).trans (head_memory a ha)

variable {P : Type} [IntModule P] [LE P] [DecidableLE P]

theorem machine (p : Pointers x s i j)
    (r : StencilDotRead.Input x w (lhs s i) (rhs s j) right)
    (ll : 3≤x.ix 7) (fit : FiveStore.width s≤w)
    (sc : Scalars P) (u : ParityCode.Input F P) (ctrl : Ctrl F P) (front back : Program) :
    ∃ y j', Segment (code (front++emit cmd front.length++back) sc u)
      (pack ctrl x front.length) (pack ctrl y (front.length+size cmd)) j' ∧
      j'≤cost w ∧ y.mem 1=FiveStore.eval s i j ∧
      (∀ a, a<7 ∨ 12<a → y.ix a=x.ix a) ∧ ∀ a, 3≤a → y.mem a=x.mem a := by
  obtain ⟨y,e,h⟩ := execute p r ll fit
  obtain ⟨j',g,l⟩ := bounded sc u e ctrl front back
  exact ⟨y,j',g,l,h⟩

#print axioms head_result
#print axioms sum_eq
#print axioms machine
end StencilCellRead
