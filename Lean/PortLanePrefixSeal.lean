import PortIndexFootprint
import PortChartBlock

/-! A fixed one-word sentinel excludes allocator nodes in the control
register band. Every resident node's first word is a valid child
pointer (zero or at least 100), so a sentinel value of 1 cannot be
misread as a node. Real endpoint labels are checked separately. -/
namespace PortLanePrefixSeal
open Lean.Grind PortChart ParityCode ParityMachine
open PortIndexFootprint (Safe)
open PortIndexPhysical (Resident)
open FiveScanIndex (Tree items)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

def paint (base : Nat) : Nat → List Atom
  | 0 => []
  | k+1 => .lit base 1 :: paint (base+1) k

def program := block (paint 100 28)

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {x : Ctrl F P}

theorem lengths (base n : Nat) : (paint base n).length=n := by
  induction n generalizing base <;> simp [paint, *]

theorem written (base n : Nat) (x : Ctrl F P) (i : Nat) :
    (after sc x (paint base n)).index i=if base≤i ∧ i<base+n then 1 else x.index i := by
  induction n generalizing base x with
  | zero =>
    simp [paint,after,Nat.add_zero] <;> omega
  | succ n ih =>
    rw [paint,after,ih]
    by_cases eq : i=base
    · subst i
      simp [act,setI,put,show ¬base+1≤base by omega]
    · have interval : (base+1≤i ∧ i<base+1+n) ↔ (base≤i ∧ i<base+(n+1)) := by omega
      simp [act,setI,put,eq,interval]

theorem run :
    ∃ y, Runs sc u program x y 28 ∧
      (∀ i, 100≤i → i<128 → y.index i=1) ∧
      (∀ i, i<100 ∨ 128≤i → y.index i=x.index i) ∧
      y.field=x.field ∧ y.value=x.value ∧ y.result=x.result := by
  let y := after sc x (paint 100 28)
  have trace := straight sc u x (paint 100 28)
  rw [lengths] at trace
  have scalar (base n : Nat) (z : Ctrl F P) :
      (after sc z (paint base n)).field=z.field ∧
      (after sc z (paint base n)).value=z.value ∧
      (after sc z (paint base n)).result=z.result := by
    induction n generalizing base z with
    | zero => exact ⟨rfl,rfl,rfl⟩
    | succ n ih => exact ih (base+1) (setI z base 1)
  have same : y.field=x.field ∧ y.value=x.value ∧ y.result=x.result := scalar 100 28 x
  refine ⟨y,trace,?_,?_,same⟩
  · intro i lo hi; exact (written 100 28 x i).trans (ite_eq_left ⟨lo,hi⟩)
  · intro i no
    exact (written 100 28 x i).trans (ite_eq_right (by omega))

theorem fromSealed {n : Nat} {f ix : Nat → Nat} {t : Tree Nat Nat} {p : Nat}
    (h : Resident n f ix t p) (guard : ∀ i, 100≤i → i<128 → ix i=1)
    (highItem : ∀ i∈items t, 128≤i) :
    Safe (fun i => 128≤i) n f ix t p := by
  induction h with
  | nil => exact .nil
  | @node m l r item a lp rp lo hi iLo iHi tag left word right mark lr rr il ir =>
    have node : 128≤a := by
      by_cases good : 128≤a
      · exact good
      · have eq : lp=1 := left.symm.trans (guard a lo (by omega))
        rcases lr.room with z | b <;> omega
    have high : 128≤item := highItem item (by simp [items])
    exact .node lo hi iLo iHi high node (by omega) (by omega) (by omega)
      tag left word right mark
      (il (fun i mem => highItem i (by simp [items,mem])))
      (ir (fun i mem => highItem i (by simp [items,mem])))

theorem bank {n heapBase freshBase : Nat} {f ix : Nat → Nat} {t : Tree Nat Nat} {p : Nat}
    (h : Resident n f ix t p) (guard : ∀ i, 100≤i → i<128 → ix i=1)
    (highItem : ∀ i∈items t, 128≤i) (before : n≤heapBase) :
    Safe (fun i => 128≤i ∧ (i<heapBase ∨ freshBase≤i)) n f ix t p := by
  have safe := fromSealed h guard highItem
  clear h guard highItem
  induction safe with
  | nil => exact .nil
  | @node m l r item a lp rp lo hi iLo iHi fItem f0 f1 f2 f3 tag left word right mark lr rr il ir =>
    exact .node lo hi iLo iHi ⟨fItem,.inl (by omega)⟩ ⟨f0,.inl (by omega)⟩
      ⟨f1,.inl (by omega)⟩ ⟨f2,.inl (by omega)⟩ ⟨f3,.inl (by omega)⟩
      tag left word right mark il ir

#print axioms bank
#print axioms run
#print axioms fromSealed
end PortLanePrefixSeal
