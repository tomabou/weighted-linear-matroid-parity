import StencilCode
import FiveStore
import RollLayer

/-!
Exact sparse rebuild using the actual machine's index and field tapes.
Index registers 0..9 are the immutable header:
  N, base, product, productStride, leftCoeffs, rightCoeffs,
  leftRowPointers, rightCachePointers, cache, output.
The row-selector and cache-selector banks hold pointers, not scalar
matrix entries or precomputed answers. A missing sparse slot is encoded
by its own index and coefficient zero.  Registers 10..21 and field
register 0 are local scratch.  Base and output are N by N row major;
product has runtime row stride D ≥ N. Only one temporary row is needed.
-/
namespace StencilModel
open Lean.Grind FiveStore
open RollCode (Tape)

variable {F : Type} [Field F] {x y z : Tape F} {s : Store F}
  {i j k N D : Nat}

def src (m : Sparse F) (i : Nat) := ((m i).map Prod.fst).getD i
def wt (m : Sparse F) (i : Nat) := ((m i).map Prod.snd).getD 0

def cache (s : Store F) (i j : Nat) :=
  wt s.left i * s.base (src s.left i) j + s.base i j

theorem left (s : Store F) (i j : Nat) :
    cache s i j = act (fun t => s.base t j) i (s.left i) := by
  unfold cache wt src
  cases e : s.left i with
  | none => simp [act,Semiring.zero_mul];grind
  | some p => simp [act,Semiring.add_comm]

theorem right (s : Store F) (i j : Nat) :
    cache s i j + wt s.right j * cache s i (src s.right j) = sparse s i j := by
  rw [sparse,transpose_act]
  unfold src wt
  cases e : s.right j with
  | none => simp [act,left,Semiring.zero_mul,Semiring.add_zero]
  | some p => simp [act,left]

def Outside (x : Tape F) (a : Nat) :=
  a<x.ix 8 ∨ x.ix 8+x.ix 0≤a ∧ a<x.ix 9

def Known (x : Tape F) (a : Nat) (v : F) := 0<a ∧ Outside x a ∧ x.mem a=v

structure Slots (s : Store F) (N : Nat) (x : Tape F) : Prop where
  lptr : 22≤x.ix 6
  rptr : 22≤x.ix 7
  left : ∀ i, i<N → src s.left i < N
  right : ∀ j, j<N → src s.right j < N
  rows : ∀ i, i<N → x.ix (x.ix 6+i)=x.ix 1+src s.left i*N
  cols : ∀ j, j<N → x.ix (x.ix 7+j)=x.ix 8+src s.right j
  leftCoeff : ∀ i, i<N → Known x (x.ix 4+i) (wt s.left i)
  rightCoeff : ∀ j, j<N → Known x (x.ix 5+j) (wt s.right j)
  base : ∀ i, i<N → ∀ j, j<N → Known x (x.ix 1+i*N+j) (s.base i j)

structure Input (s : Store F) (N D : Nat) (x : Tape F) : Prop extends Slots s N x where
  dim : x.ix 0=N
  stride : x.ix 3=D
  wide : N≤D
  low : 0<x.ix 8
  room : x.ix 8+N≤x.ix 9
  product : ∀ i, i<N → ∀ j, j<N → Known x (x.ix 2+i*D+j) (dot i j s.uv)

def Free (i : Nat) := i<10 ∨ 22≤i

structure Static (x y : Tape F) : Prop where
  index : ∀ i, Free i → y.ix i=x.ix i
  stable : ∀ i, 0<i → Outside x i → y.mem i=x.mem i

omit [Field F] in
theorem Static.read {v : F} (r : Static x y) (h : Known x k v) : y.mem k=v :=
  (r.stable k h.1 h.2.1).trans h.2.2

def Done (s : Store F) (N : Nat) (x y : Tape F) (i : Nat) :=
  ∀ a, a<i → ∀ b, b<N → y.mem (x.ix 9+a*N+b)=eval s a b

structure Row (s : Store F) (N D : Nat) (x y : Tape F) (i : Nat) : Prop
    extends Static x y where
  atRow : y.ix 10=i
  base : y.ix 12=x.ix 1+i*N
  coeff : y.ix 13=x.ix 4+i
  selector : y.ix 14=x.ix 6+i
  product : y.ix 20=x.ix 2+i*D
  dest : y.ix 21=x.ix 9+i*N
  done : Done s N x y i

omit [Field F] in
theorem earlier (x : Tape F) (hi : i<k) (hj : j<N) :
    x.ix 9+i*N+j < x.ix 9+k*N := by
  rw [Nat.add_assoc]
  exact Nat.add_lt_add_left (RollLayer.address hi hj) _

#print axioms left
#print axioms right
#print axioms Static.read
end StencilModel
