import StencilFull

/-! Allocate a fresh zero-filled row-major matrix and save its pointer.
Both dimensions come from (preserved) index registers; all pointer and
initialization work is charged. A zero-element input to RollExpand is
used to fill every entry of the destination. -/
namespace StencilClear
open Lean.Grind ParityMachine StencilCode
open RollCode (Tape setI)

def setup (d m n : Nat) : List Atom :=
  [.mov d 2,.mov 0 2,.set 6 0,.set 7 0,.mov 8 m,.mov 9 n]

def cmd (d m n : Nat) := block (setup d m n) ;;ₜ .part RollExpand.cmd
def cost (r c : Nat) := 6+18*(r*c)

variable {F : Type} [Field F] [DecidableEq F]
  {x y : Tape F} {d m n r c : Nat}

structure Placed (x y : Tape F) (d r c : Nat) : Prop where
  base : y.ix d=x.ix 2
  endPtr : y.ix 2=x.ix 2+r*c
  fixed : ∀ i, 10≤i → i≠d → y.ix i=x.ix i
  stable : ∀ i, 2≤i → i<x.ix 2 → y.mem i=x.mem i
  data : ∀ i, i<r → ∀ j, j<c → y.mem (y.ix d+i*c+j)=0

structure Prepared (x y : Tape F) (d r c : Nat) : Prop where
  header : RollExpand.Input y
  base : y.ix d=x.ix 2
  free : y.ix 2=x.ix 2
  rows : y.ix 8=r
  cols : y.ix 9=c
  empty : y.ix 6=0
  fixed : ∀ i, 10≤i → i≠d → y.ix i=x.ix i
  mem : y.mem=x.mem

theorem prepare (lo : 2≤x.ix 2) (safe : 10≤d) (sm : 10≤m) (sn : 10≤n)
    (nm : m≠d) (nn : n≠d) (rows : x.ix m=r) (cols : x.ix n=c)
    (rp : 0<r) (cp : 0<c) :
    ∃ y, Runs (block (setup d m n)) x y 6 ∧ Prepared x y d r c := by
  let y := after x (setup d m n)
  have preserve (i : Nat) (hi : 10≤i) (ne : i≠d) : y.ix i=x.ix i := by
    simp only [y,setup,after,act,setI,put,ne,ite_false]
    grind
  have base : y.ix d=x.ix 2 := by simp only [y,setup,after,act,setI,put,ite_true];grind
  have a : y.ix 8=r := by simp only [y,setup,after,act,setI,put,ite_true];grind
  have b : y.ix 9=c := by simp only [y,setup,after,act,setI,put,ite_true];grind
  have ptr : y.ix 2=x.ix 2 := by simp only [y,setup,after,act,setI,put];grind
  have src : y.ix 0=x.ix 2 := by simp only [y,setup,after,act,setI,put,ite_true];grind
  have empty : y.ix 6=0 := rfl
  have zero : y.ix 7=0 := rfl
  refine ⟨y,straight x _,⟨?_,?_,?_,?_,?_⟩,base,ptr,a,b,empty,preserve,rfl⟩
  all_goals first | rw [empty,Nat.zero_mul];omega | omega

theorem clear (lo : 2≤x.ix 2) (safe : 10≤d) (sm : 10≤m) (sn : 10≤n)
    (nm : m≠d) (nn : n≠d) (rows : x.ix m=r) (cols : x.ix n=c)
    (rp : 0<r) (cp : 0<c) :
    ∃ y, Runs (cmd d m n) x y (cost r c) ∧ Placed x y d r c := by
  obtain ⟨z,e,k⟩ := prepare lo safe sm sn nm nn rows cols rp cp
  obtain ⟨y,g,o⟩ := RollExpand.run k.header
  rw [k.rows,k.cols] at g
  have addr := (o.fixed d (by unfold RollBand.free;omega) (by omega)).trans k.base
  refine ⟨y,e.seq (part g),addr,?_,?_,?_,?_⟩
  · rw [o.dest,k.rows,k.cols,k.free]
  · intro i hi ne
    exact (o.fixed i (by unfold RollBand.free;omega) (by omega)).trans (k.fixed i hi ne)
  · intro i l lt
    rw [o.stable i l (by rw [k.free];exact lt),k.mem]
  · intro i hi j hj
    have atCell := o.data i (by rw [k.rows];exact hi) j (by rw [k.cols];exact hj)
    rw [k.empty,k.cols,k.free,ite_eq_right (by omega)] at atCell
    rw [addr]
    exact atCell

#print axioms prepare
#print axioms clear
end StencilClear
