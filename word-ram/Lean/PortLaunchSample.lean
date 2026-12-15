import PortLaunchSorted
import ForestDeskProbe

/-! The first receipt now uses the *actual* row and column order read
from the physical arrays. Its matrix is the live chart. No receipt for
the unordered scan is inserted alongside it. -/
namespace PortLaunch
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart PortPivot
  PortPrefix PortBill
open TensorBlocks (Table)
open BoardCalendar (Sample)
open ForestLine.Executable (Shelf Desk)

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {t : Table} {D : Job F P} {z : Ctrl F P}
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

omit [DecidableEq P] in
theorem canonicalAxes (D : Job F P) :
    PortLedger.UniqueIn (orderedR D ++ orderedC D) (List.range D.N) ∧
    (orderedR D).Perm (phase2 D.u D.d).B ∧ (orderedC D).Perm (phase2 D.u D.d).N := by
  have p := partition D
  apply PortBitmapDesk.canonical
  exact ⟨p.nodup_iff.mp List.nodup_range,fun _ m => List.mem_range.mpr
    (Nat.lt_of_lt_of_le (List.mem_range.mp (p.mem_iff.mpr m)) D.dim)⟩

#print axioms canonicalAxes

namespace Sorted

theorem start (h : Sorted t D z) :
    PortWeighted.Started t skip D (jump z (addr (readyBody t skip))) :=
  PortWeighted.started rfl ((Still.refl z).jump _ |>.fresh h.fresh)

theorem panel (h : Sorted t D z) :
    (desk D.u D.sc t z).shelf =
      ⟨(phase2 D.u D.d).B,(phase2 D.u D.d).N,[],[],
        (phase2 D.u D.d).M,fun _ _ => 0⟩ :=
  by have e := shelfRead h.start;exact e

theorem valid (h : Sorted t D z) : (desk D.u D.sc t z).LiveState D.sc :=
  by have e := live h.start;exact e

theorem noMeet (h : Sorted t D z) : (desk D.u D.sc t z).meet = none :=
  by have e := calm h.start;exact h.valid.exactMeet.mpr e

def sample (h : Sorted t D z) : Sample F P where
  s := BoardCalendar.init (desk D.u D.sc t z)
  cap := none
  R := orderedR D
  C := orderedC D
  rows := by
    change (orderedR D).Perm (desk D.u D.sc t z).shelf.rows
    rw [h.panel]
    simpa only [Shelf.rows,List.append_nil] using! (canonicalAxes D).2.1
  cols := by
    change (orderedC D).Perm (desk D.u D.sc t z).shelf.cols
    rw [h.panel]
    simpa only [Shelf.cols,List.append_nil] using! (canonicalAxes D).2.2
  sparse := h.valid.sparse

theorem exactTime (h : Sorted t D z) :
    h.sample.timed D.sc = (desk D.u D.sc t z).timed none D.sc :=
  Desk.order_eq h.sample.sparse h.sample.rows h.sample.cols

def log (h : Sorted t D z) := PortOuterDebit.put (initialLog D) h.sample.shot

theorem entry (h : Sorted t D z) :
    Certified D.u.m D.u.n h.log ∧ Extends (initialLog D) h.log ∧
    size h.log=size (initialLog D)+1 :=
  PortOuterDebit.entry D.u.m D.u.n (phase2 D.u D.d).M h.sample.shot (canonicalAxes D).1

theorem pay (h : Sorted t D z) {c : Nat} (cap : 128≤c) (deg R : Nat) :
    8192*D.u.n ≤ cost (diff (spent D.u.n h.log) (spent D.u.n (initialLog D)))
      (PortFuel.prices D.u.n c deg R) := by
  rw [log,PortOuterDebit.debit,PortFuel.scale]
  have high : 128≤PortAdaptive.factor c deg D.u.n :=
    Nat.le_trans cap (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))
  have width := Nat.le_mul_of_pos_right (physical D.u.n+FiveScan.reads h.sample.shot.task)
    (FiveBound.width_pos D.positive)
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ high)
  simp only [cost,PhaseMachine.Bill.price,rent,Nat.zero_mul,Nat.add_zero]
  unfold PortBill.physical at *
  omega
#print axioms start
#print axioms panel
#print axioms valid
#print axioms noMeet
#print axioms exactTime
#print axioms entry
#print axioms pay

end Sorted
end PortLaunch
