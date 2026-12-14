import PortCueBook

namespace PortCue
open Lean.Grind ParityCode ParityPrice
open PortPrefix (Book size spent diff)
open PortBill (physical cost)
open PortChart.Exit.Sweeper (Cue)
open PortChart.Exit.Sweeper.Driver (price)
open FiveRoundsWork (Batch)
open PhaseMachine (Bill)
open TensorBlocks (Table)

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2600000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {n c : Nat}

def widthWords (bs : List Batch) := (bs.map (fun b=>b.body.length)).sum

theorem opsCost (bs : List Batch) :
    FiveBill.touches (bs.map (opcode F))=widthWords bs+bs.length ∧
    FiveStoreBudget.adds (bs.map (opcode F))=0 := by
  induction bs with
  | nil => exact ⟨rfl,rfl⟩
  | cons b bs ih =>
    have one : FiveBill.cells (opcode F b)=b.body.length+1 := by
      cases b with
      | mk row r d H => cases row <;> rfl
    constructor
    · change FiveBill.cells (opcode F b)+FiveBill.touches (bs.map (opcode F)) =
        (b.body.length+widthWords bs)+(bs.length+1)
      rw [one,ih.1]
      omega
    change FiveStoreBudget.credit (opcode F b)+FiveStoreBudget.adds (bs.map (opcode F))=0
    rw [(neutral b (F:=F)).2.2.1,ih.2]

theorem debit (v : Book F P) (bs : List Batch) :
    diff (spent n (append v bs)) (spent n v)=
      (⟨widthWords bs+2*bs.length,0,0,0⟩ : Bill) := by
  have law := opsCost bs (F:=F)
  have edits : FiveBill.touches (v.log.edits++bs.map (opcode F))=
      FiveBill.touches v.log.edits+(widthWords bs+bs.length) := by
    rw [FiveBill.touches,List.map_append,List.sum_append_nat,←FiveBill.touches,←FiveBill.touches,law.1]
  have adds : FiveStoreBudget.adds (v.log.edits++bs.map (opcode F))=FiveStoreBudget.adds v.log.edits := by
    rw [FiveStoreBudget.adds,List.map_append,List.sum_append_nat,←FiveStoreBudget.adds,
      ←FiveStoreBudget.adds,law.2,Nat.add_zero]
  simp only [diff,spent,PortPrefix.tab,PortBill.invoice,PortBill.visits,append,
    edits,adds,List.length_append,List.length_map,Nat.sub_self]
  congr 1
  omega

theorem pay (t : Table) (hn : 0<n) (bs : List Batch) (nonempty : bs≠[])
    (v : Book F P) (hc : StencilShearLoop.factor t≤c) (deg R : Nat) :
    price t (FiveBound.width n) (widthWords bs) ≤
      cost (diff (spent n (append v bs)) (spent n v)) (PortFuel.prices n c deg R) := by
  have factor : StencilShearLoop.factor t≤PortAdaptive.factor c deg n :=
    Nat.le_trans hc (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))
  have base : 1≤PortAdaptive.factor c deg n :=
    Nat.le_trans (by unfold StencilShearLoop.factor;omega) factor
  have b : 0<FiveBound.width n := FiveBound.width_pos hn
  have extra : 0<bs.length := List.length_pos_iff.mpr nonempty
  rw [debit,PortFuel.scale]
  simp only [cost,Bill.price,PortBill.rent,Nat.zero_mul,Nat.add_zero]
  unfold price
  have one : 1≤PortAdaptive.factor c deg n*(2*bs.length*FiveBound.width n) :=
    Nat.le_trans base (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos (by decide) extra) b))
  have p := Nat.mul_le_mul_right (widthWords bs*FiveBound.width n) factor
  rw [Nat.add_mul,Nat.mul_add]
  rw [Nat.mul_left_comm (widthWords bs)]
  exact Nat.add_le_add p one

#print axioms debit
#print axioms pay
end PortCue
