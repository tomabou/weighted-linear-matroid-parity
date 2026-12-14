import StencilClipSpec
import PortPivotSeries
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Unused paired slots remain physically zero. The list here is the
*actual remaining allocation queue*, not only the dormant current axes.
This invariant persists through ambient pivots, rotations, both shears,
and the masked border after the head has been removed. -/
namespace PortClipVacant
open Lean.Grind StencilClipSpec PortPivotSeries
open FiveStore (Store Mat eval dense Op)
open StencilPivotQueue (Pairs)
variable {F : Type} [Field F] {A : Mat F} {H : Nat→Bool} {rev : Bool}
  {d r b t i j k n N : Nat} {U : List Nat} {xs : Pairs}

def Pair (k i : Nat) := i=2*k ∨ i=2*k+1

def Zero (A : Mat F) (U : List Nat) := ∀ k∈U,∀ i,Pair k i → fresh A i i

theorem Zero.pop (h : Zero A (k::U)) : Zero A U :=
  fun i l=>h i (List.mem_cons_of_mem _ l)

theorem Zero.head (h : Zero A (k::U)) (a : Pair k t) (b' : Pair k b) :
    fresh A t b :=
  ⟨(h k List.mem_cons_self t a).1,(h k List.mem_cons_self b b').2⟩

theorem Zero.extend (h : Zero A (k::U)) (once : (k::U).Nodup)
    (a : Pair k t) (b' : Pair k b) :
    Zero (dense A (update A H rev d r t b)) U := by
  intro m hm i hi
  have n : k≠m := fun e=>(List.nodup_cons.mp once).1 (e.symm ▸ hm)
  have g := h.pop m hm i hi
  unfold Pair at hi a b'
  exact ⟨preserve g.1 (by omega),preserveCol g.2 (by omega)⟩

theorem Zero.pivot (h : Zero A U) (nz : A d r≠0) :
    Zero (FiveGraft.pivot A d r) U := by
  intro k hk i l
  obtain ⟨p,q⟩ := h k hk i l
  have row : i≠d := fun eq=>nz (eq ▸ p r)
  have col : i≠r := fun eq=>nz (eq ▸ q d)
  rw [←FivePivot.exact_dense nz]
  constructor
  · intro j
    simp only [dense,FivePivot.op,FivePivot.left,if_neg row,p]
    grind
  intro j
  simp only [dense,FivePivot.op,FivePivot.right,if_neg col,q,Field.div_eq_mul_inv]
  grind

theorem Zero.many (h : Zero A U) (legal : Legal N A xs) : Zero (ambient A xs) U := by
  induction xs generalizing A with
  | nil => exact h
  | cons edge xs ih =>
    obtain ⟨d,r⟩ := edge
    exact ih (h.pivot legal.2.2.1) legal.2.2.2

theorem Zero.row (h : Zero A U) (d r : Nat) (L : List Nat) :
    Zero (dense A (.row d r L)) U := by
  intro k hk i l
  obtain ⟨p,q⟩ := h k hk i l
  constructor
  · intro j
    simp only [dense,FiveStore.rowCoeff,p,Field.div_eq_mul_inv]
    grind
  intro j
  simp only [dense,q]
  grind

theorem Zero.col (h : Zero A U) (d r : Nat) (L : List Nat) :
    Zero (dense A (.col d r L)) U := by
  intro k hk i l
  obtain ⟨p,q⟩ := h k hk i l
  constructor
  · intro j
    simp only [dense,p]
    grind
  intro j
  simp only [dense,FiveStore.colCoeff,q,Field.div_eq_mul_inv]
  grind

variable [DecidableEq F] {s z : Store F} {w : Nat}

theorem Zero.routed (h : Zero (eval s) U) (legal : Legal N (eval s) xs) (n : Nat) :
    Zero (eval (store n s xs)) U := by
  rw [agreement n legal]
  exact h.many legal

theorem Zero.tick (h : Zero (eval s) (k::U)) (once : (k::U).Nodup)
    (a : Pair k t) (b' : Pair k b)
    (op : FiveStoreBudget.tick w s (update (eval s) H rev d r t b)=some (z,n)) :
    Zero (eval z) U := by
  rw [(FiveStoreBudget.tick_spec op).1]
  exact h.extend once a b'

#print axioms Zero.routed
#print axioms Zero.tick
end PortClipVacant
