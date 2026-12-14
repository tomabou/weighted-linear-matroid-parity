import PortChartBoundaryClone
/-! A fresh tip agrees on the interior with its exterior
source, also against interior copies of older axes. -/
namespace PortChart.Exit.Boundary
open Lean.Grind ParityCode ParityPrice ParityBud ParityConnectGate ParityPeelPass
  ParityShieldRound ParityShieldCarry ForestLine.Executable
open ForestLine (Touch)
open Reopen Reopen.Gauge Reopen.Gauge.Heritage Reopen.Gauge.Mixed
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7100
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w : Books P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {h : Harvest F P}
  {k l i j x y : Nat} {L : List Nat}

open ParityBridge ParityInsertAug ParityNonzero ParityConnectPivot
  PortChart.Boundary ParityBud
open ParityPivotDual (col)
variable {b : Proposal F (Lex P)} {G : ParityBR.Graph Nat}
  {v n : Nat→Lex P} {A M : Nat→Nat→F} {e r t : Nat}

variable {side : Bool} {o d : Option Nat} {z g : Nat}


theorem flipPanel (b : Proposal F (Lex P)) (side : Bool) (i j : Nat) :
    panel b side i j=panel b (!side) j i := by cases side <;>rfl

theorem opposite (ann : Annotated b G) (mk : k∈b.new)
    (on : b.zones k (copies b side k)=true) :
    b.zones k (copies b (!side) k)=false ∧ b.zones k (shadow b side k)=false := by
  have := splitMasks ann mk side
  have n := foldSide ann mk side
  grind only

theorem tipClone (ann : Annotated b G) (mk : k∈b.new)
    (on : b.zones k (copies b side k)=true)
    (c : Origin b (!side) j y d) (inside : b.zones k j=true) :
    panel b side (copies b side k) j=panel b side (shadow b side k) j := by
  have r : Origin b side (copies b side k) (shadow b side k) (some k):=.copy mk
  have flag : allows b (copies b side k) (some k) j=true := decide_eq_true (on.trans inside.symm)
  have eq : allows b j d (copies b side k)=allows b j d (shadow b side k) := by
    cases c with
    | first => rfl
    | @copy l ml =>
      have h:=opposite ann mk on
      have ne : l≠k := by intro e;subst l;rw [h.1] at inside;contradiction
      have sub:=below ann (ports ann mk).mem ml ne inside
      have e : b.zones l (copies b side k)=false := by
        rw [twoSame ann mk (ports ann ml).mem ne.symm side]
        exact Bool.eq_false_iff.mpr (fun q=>Bool.false_ne_true (h.1.symm.trans (sub _ q)))
      have f : b.zones l (shadow b side k)=false :=
        Bool.eq_false_iff.mpr (fun q=>Bool.false_ne_true (h.2.symm.trans (sub _ q)))
      simp only [allows,e,f]
  rw [picture ann r c,picture ann (.first (r.base ann)) c,flag,eq]
  rfl

theorem pivotCell (ann : Annotated b G) (mk : k∈b.new)
    (on : b.zones k (copies b side k)=true) :
    panel b side (copies b side k) (shadow b (!side) k)≠0 := by
  have c : Origin b (!side) (copies b (!side) k) (shadow b (!side) k) (some k):=.copy mk
  have shadowOn : b.zones k (shadow b (!side) k)=true := by
    have := (opposite ann mk on).1
    have ne := splitMasks ann mk (!side)
    grind only
  rw [tipClone ann mk on (.first (c.base ann)) shadowOn]
  have r : Origin b side (copies b side k) (shadow b side k) (some k):=.copy mk
  rw [picture ann (.first (r.base ann)) (.first (c.base ann)), ite_eq_left ⟨rfl,rfl⟩]
  cases side <;>exact (ann.only.1.row _ (srcR ann mk)).2.2

#print axioms flipPanel
#print axioms opposite
#print axioms tipClone
#print axioms pivotCell
end PortChart.Exit.Boundary
