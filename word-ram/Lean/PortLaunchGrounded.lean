import PortLaunchEnter
import ForestGrounded
import ForestDeskProbe

/-!
The physical bank decodes to a shelf representing the sheared ground
matrix, with a true basis and the empty ordered dummy list. The
deterministic collision scan has no hit. No idle-pair inequality,
virtual pivot log or post-exchange regularity hypothesis is needed.
-/
namespace PortLaunch
open Lean.Grind ParityCode ParityPrice SinglePortStart ParityBud
  PortController PortPivot PortEvent PortChart ForestLine.Executable
  PortWeighted ParityGuard ParityDefect
open TensorBlocks (Table)
variable {F P : Type} [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Field F] [DecidableEq F]
  [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {D : Job F P} {y : Ctrl F P} {t : Table} {price : Cmd}

theorem grounded (h : Started t price D y) :
    (desk D.u D.sc t y).shelf.Grounded (normalized D.u) D.u.rows
      (ends (ordinary D.u ++ units D.u)) := by
  have v := phase2_valid D.win D.stamped D.even
  have sp := (live h).sparse
  rw [shelfRead h] at sp ⊢
  exact ⟨v.part,v.basis,v.rep,sp⟩

theorem noMeet (h : Started t price D y) : (desk D.u D.sc t y).meet = none :=
  (live h).exactMeet.mpr (calm h)

theorem startCost (h : Started t price D y) :
    let a := desk D.u D.sc t y
    a.shelf.Layout [] ∧
    defect a.shelf.B (ordinary D.u ++ units D.u) + 2 = D.u.m ∧
    (a.queries .plus).length + (a.queries .idle).length ≤ span D.u := by
  let a := desk D.u D.sc t y
  have size : a.shelf.axes.length = span D.u := by
    have e := (grounded h).part.length_eq
    change (ends (ordinary D.u ++ units D.u)).length = (a.shelf.B ++ a.shelf.N).length at e
    rw [fullLabels D.u D.even,List.length_range] at e
    simpa only [Shelf.axes,Shelf.rows,Shelf.cols,show a.shelf.D=[] from rfl,
      show a.shelf.E=[] from rfl,List.append_nil] using e.symm
  refine ⟨⟨rfl,rfl⟩,?_,Nat.le_trans a.linear (Nat.le_of_eq size)⟩
  change defect (desk D.u D.sc t y).shelf.B _ + 2 = D.u.m
  rw [shelfRead h]
  exact h.defect

theorem extend {e : Clip} (h : Started t price D y)
    (fresh : (desk D.u D.sc t y).shelf.Fresh e) :
    let a := (desk D.u D.sc t y).shelf
    (a.applyClip e).Grounded (normalized D.u) D.u.rows (ends (ordinary D.u ++ units D.u)) ∧
    (a.applyClip e).Layout (a.inserted e []) :=
  ⟨(grounded h).extend fresh,(startCost h).1.extend e⟩

#print axioms grounded
#print axioms noMeet
#print axioms startCost
#print axioms extend
end PortLaunch
