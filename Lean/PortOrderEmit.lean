import PortOrderSetup
/-! A write-only stream with an exact output cursor.
Frames include all metadata, roles, values and matrix fields. -/
namespace PortOrder
open Lean.Grind ParityCode ParityMachine
open PortChart hiding key read physical
open PortChart.Replay (hop hopRun jumped)
open PortPivot (phase2 lead trail)
open PortBill (physical)
open PortLaunch.Records (base ptr)
open TensorBlocks (Table)
open StencilPort (header)
open PortScanArena (Arena)
open ParityPriceDigits (count)
open PortRoster (Slot)
open ParityGuard (Role)
open ForestLine.Executable (Desk)
open FiveScanIndex (Tree items depth)
open PortRecordBank (Trees)
open PortScanTariff (packet)
open PortZero (lanes audience root)
set_option maxHeartbeats 2200000
set_option maxRecDepth 6700
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
    {i j k l n m h b d s p q N R : Nat}

open PortChart.Replay (Untouched)
open PortFreshBank (Space)
open PortRole (bank Words)
open PortClockShift (code)
open PortRecordBank (top)

open PeelArray (Block)
variable {xs ys : List Nat}


def spare (i : Nat) := i≠11 ∧ (i<63 ∨ 76<i)

structure Emit (x y : Ctrl F P) (xs : List Nat) : Prop where
  high : 100≤x.index 73
  stop : y.index 73=x.index 73+xs.length
  slots : Block y.index (x.index 73) xs
  same : ∀ i,spare i → i<x.index 73 ∨ y.index 73≤i → y.index i=x.index i
  val : y.value=x.value
  field : y.field=x.field
  res : y.result=x.result

namespace Emit

theorem id (lo : 100≤x.index 73) : Emit x x [] :=
  ⟨lo,rfl,trivial,fun _ _ _=>rfl,rfl,rfl,rfl⟩

theorem next (h : Emit x y xs) : 100≤y.index 73 := by rw [h.stop];exact Nat.le_trans h.high (Nat.le_add_right ..)

theorem join (h : Emit x y xs) (g : Emit y z ys) : Emit x z (xs++ys) := by
  have a := h.high
  have b := h.stop
  have c := g.stop
  refine ⟨h.high,by rw [List.length_append];omega,?_,?_,g.val.trans h.val,
    g.field.trans h.field,g.res.trans h.res⟩
  · have left : Block z.index (x.index 73) xs :=
      h.slots.copy fun i l r=>g.same i (by unfold spare;omega) (by omega)
    exact left.join (by rw [←b];exact g.slots)
  intro i m f
  exact (g.same i m (by omega)).trans (h.same i m (by omega))

theorem before (h : Emit x y []) (g : Emit y z ys) : Emit x z ys := h.join g

theorem after (h : Emit x y xs) (g : Emit y z []) : Emit x z xs := by
  simpa only [List.append_nil] using h.join g

theorem set (h : Emit x y xs) (ok : ¬spare i) (ne : i≠73) (j : Nat) :
    Emit x (setI y i j) xs := by
  have fin : i≤76 := by unfold spare at ok;omega
  have lo := h.high
  have a : (setI y i j).index 73=y.index 73 := set_ne _ _ (Ne.symm ne)
  refine ⟨lo,a.trans h.stop,h.slots.copy ?_,?_,h.val,h.field,h.res⟩
  · intro k l _
    exact set_ne _ _ (by omega)
  intro k m c
  rw [a] at c
  exact (set_ne _ _ (by intro e;subst k;contradiction)).trans (h.same k m c)

theorem low (h : Emit x y xs) (a : spare i) (b : i<100) : y.index i=x.index i :=
  h.same i a (.inl (Nat.lt_of_lt_of_le b h.high))
end Emit

def pushOps : List Atom := [.save 73 66,.inc 73]

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P} {D : Job F P} {a : Desk F P} {trees : Trees}

theorem push (sc : Scalars P) (lo : 100≤x.index 73) :
    Emit x (after sc x pushOps) [x.index 66] ∧
    ∀ i,63≤i → i≤68 → (after sc x pushOps).index i=x.index i := by
  have ne : x.index 73≠73 := by omega
  simp only [pushOps,after,act,set_ne _ _ (Ne.symm ne)]
  refine ⟨⟨lo,?_,?_,?_,rfl,rfl,rfl⟩,?_⟩
  · rw [set_eq];rfl
  · exact ⟨(set_ne _ _ ne).trans (set_eq _ _ _),trivial⟩
  · intro i a b
    rw [set_eq] at b
    unfold spare at a
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega)]
  intro i l r
  rw [set_ne _ _ (by omega),set_ne _ _ (by omega)]

#print axioms Emit.join
#print axioms push
end PortOrder
