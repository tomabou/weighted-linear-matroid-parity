import PortScanTariff
import PortDeadlineSort
import PortDeadlineTable

/-!
A complete binary sorting tree padded from N labels fits the per-scan
packet allowance, with no capacity or leaf-count promise from the caller.
Four height-index sorts may each build a fresh descriptor bank, as well
as pop every leaf. Filling the actual height leaves, arranging physical
banks, and driving lane filters are separate obligations.
-/
namespace PortScanSort
open Lean.Grind PortBill PortScanTariff
open PortDeadlineModel (HeapLayout)
open PortDeadlineOrder (Stream)
open PortDeadlineSort (Map TapeStream)
open PortDeadlineWalk (words)
open PortChart (Runs)
open PortDeadlineTree (Tree)
open TensorBlocks (Table)
open ParityCode

variable {n N d : Nat} {t : Table}

def levels (N : Nat) := N.log2+1

theorem padded (hn : 0<N) :
    N<2^levels N ∧ 2^levels N≤2*N ∧ levels N≤PortDeadlineBudget.height N := by
  have lo := Nat.log2_self_le (show N≠0 by omega)
  have log := FiveIndexCost.monotone (Nat.le_mul_of_pos_right N hn)
  refine ⟨Nat.lt_log2_self,?_,Nat.succ_le_succ log⟩
  rw [levels,Nat.pow_succ,Nat.mul_comm]
  exact Nat.mul_le_mul_left _ lo

theorem leaves {Q : Type} (s : Tree Q d) : PortDeadlineOrder.Tree.count s≤2^d := by
  induction s with
  | leaf v => cases v <;> simp [PortDeadlineOrder.Tree.count]
  | fork _ l r il ir => rw [PortDeadlineOrder.Tree.count,Nat.pow_succ];omega

theorem paySort (t : Table) (hn : 0<n) (hd : d≤levels (physical n)) {Q : Type}
    (s : Tree Q d) :
    (28*d+17)*PortDeadlineOrder.Tree.count s+3 ≤ 3*physical n*packet t n := by
  have pos : 0<physical n := Nat.mul_pos (by decide : 0<64) hn
  obtain ⟨_,pad,lim⟩ := padded pos
  have hi := Nat.le_trans hd lim
  have count := Nat.le_trans (leaves s)
    (Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2) hd) pad)
  have unit : 28*d+17≤packet t n ∧ 3≤packet t n := by unfold packet; omega
  have cap := Nat.mul_le_mul count unit.1
  rw [Nat.mul_comm (PortDeadlineOrder.Tree.count s)] at cap
  have extra : 3≤physical n*packet t n := Nat.le_trans unit.2 (Nat.le_mul_of_pos_left _ pos)
  rw [Nat.mul_assoc 2] at cap
  rw [Nat.mul_assoc 3]
  omega

theorem payTable (t : Table) (hn : 0<n) (hd : d≤levels (physical n)) :
    40*(2^d-1)+19≤2*physical n*packet t n := by
  have pos : 0<physical n := Nat.mul_pos (by decide : 0<64) hn
  have cap := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2) hd) (padded pos).2.1
  have big := Nat.mul_le_mul_left (2*physical n) (show 64≤packet t n by unfold packet;omega)
  omega

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {x : Ctrl F P} {cutoff stop D R : Nat}

theorem table (t : Table) (sc : Scalars P) (u : Input F P)
    (hn : 0<u.n) (hd : d≤levels (physical u.n))
    (h : PortDeadlineTable.Ready x D R (2^d-1)) (low : 100≤D) :
    ∃ y, Runs sc u PortDeadlineTable.program x y (2*physical u.n*packet t u.n) ∧
      (∀ j<2*(2^d-1)+1, words y (D+4*j)=PortDeadlineTable.job D R j) ∧
      (∀ i, 100≤i → (i<D ∨ D+4+8*(2^d-1)≤i) → y.index i=x.index i) ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result := by
  obtain ⟨y,r,out⟩ := PortDeadlineTable.run (sc:=sc) (u:=u) h low
  exact ⟨y,r.mono (payTable t hn hd),out⟩

variable [Std.IsLinearOrder P] {l : HeapLayout d}

theorem sort (t : Table) (sc : Scalars P) (u : Input F P)
    (hn : 0<u.n) (hd : d≤levels (physical u.n)) (m : Map l cutoff stop x) :
    ∃ y xs, Runs sc u PortDeadlineSort.program x y (3*physical u.n*packet t u.n) ∧
      Stream (l.state x) xs ∧ xs.Pairwise (fun a b => a.1≤b.1) ∧
      xs.length=PortDeadlineOrder.Tree.count (l.state x) ∧ TapeStream x y xs := by
  obtain ⟨y,xs,r,out⟩ := PortDeadlineSort.sort (sc:=sc) (u:=u) m
  exact ⟨y,xs,r.mono (paySort t hn hd _),out⟩

theorem four (t : Table) (n : Nat) :
    4*(2*physical n*packet t n+3*physical n*packet t n)=20*physical n*packet t n := by
  simp only [Nat.mul_assoc];omega

#print axioms padded
#print axioms leaves
#print axioms paySort
#print axioms table
#print axioms sort
#print axioms four
end PortScanSort
