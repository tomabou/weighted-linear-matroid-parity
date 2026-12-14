import PortClassRole
import PortLaunchSample
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The arrays dispatched to the stable sorter coincide with the
actual first ordered candidate task of the verified physical run. -/
namespace PortClass
open Lean.Grind ParityMachine ParityCode ParityRectRun PortChart
open PortRoster (Roster Slot)
open PeelArray (Block)
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {F P : Type} {x y z : Ctrl F P} {u : Input F P}
    {M B Q T i j k A p q l d : Nat} {r : Roster} {g : Nat→Nat}
    {plus row : Bool} {L : List Nat}

open PortRoster (initial)
open PortLaunch (Sorted orderedR orderedC canonicalAxes)
open TensorBlocks (Table)
open PortPivot
open PortController
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {t : Table} {D : Job F P}

theorem initialLabels (h : Sorted t D x)
    (words : ∀ i,i<4*D.u.n→g i=encode h.sample.shot.task i) (plus row : Bool) :
    group (4*D.u.n) (initial (phase2 D.u D.d).B (phase2 D.u D.d).N) g plus row =
      PortRecordBank.labels h.sample.shot.task plus row := by
  obtain ⟨axis,a,b⟩ := canonicalAxes D
  have perm := a.append b
  have uniq := perm.nodup_iff.mp axis.1
  have apart (i : Nat) (d : i∈(phase2 D.u D.d).B) (e : i∈(phase2 D.u D.d).N) : False :=
    (List.nodup_append.mp uniq).2.2 i d i e rfl
  refine exactLabels (R:=orderedR D) (C:=orderedC D) rfl (fun _=>rfl) axis.1
    (List.pairwise_lt_range.filter _) (List.pairwise_lt_range.filter _) ?_
    ((PortRoster.full _ apart).reorder a.symm b.symm) words plus row
  intro i m
  have l := List.mem_range.mp ((PortLaunch.partition D).mem_iff.mpr (perm.mem_iff.mp m))
  have := D.m
  unfold span at l
  omega

#print axioms initialLabels
end PortClass
