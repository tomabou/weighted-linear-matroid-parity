import WordGaugeArms
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7600
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

namespace Double
open ParityUnits WordOrbit.Stamp.Arm
variable {U : Units g.desk.s.g Nat} {c z e l : Nat}

def rhs := Expr.test (readAt 0) (.add (lit 5) .zero) (lit 6)
def delta := Expr.add (read 5 (readAt 0))
  (.mul (.reg .scale) (.load .gram (lit 8) rhs (readAt 0)))
def test := Expr.test delta .zero (.reg .labels)
def target (g : Birth F P) (i : Nat) := if i∈g.desk.shelf.axes then 6 else 5

theorem compare (a : Const ρ) (t : Forest h N g) (mi : i<N) (si : atReg ρ .inner i) :
    Eval h ρ test (bit (touched g i)) 126 := by
  have e:=(trackRead a t.rows mi si (by decide)).1
  have r : Eval h ρ rhs (target g i) 34 := by
    unfold target; split
    next s=>
      have nz : ((block g i):Int)≠0:=by simp [block,s];omega
      exact .no e nz (a.literal _ (by decide))
    next s=>
      rw [show block g i=0 by simp [block,s]] at e
      have v:=Eval.add (a.literal (h:=h) (5:Nat) (by decide)) .zero
        (show Fits b ((5:Nat):Int) from a.fits (by decide))
      exact .yes e v
  let L:=get h .gram 8 5 (block g i)
  let R:=get h .gram 8 (target g i) (block g i)
  have nl : Fits b L:=Subtype.property _
  have nr : Fits b R:=Subtype.property _
  have neg : Fits b (-1*R):=by simp [Fits] at nr ⊢;exact nr
  have valid : Fits b (L+ -1*R) ∧ (L+ -1*R≠0 ↔ touched g i=true) := by
    by_cases s:i∈g.desk.shelf.axes
    · have u:=t.read _ mi s
      unfold L R target at *
      rw [ite_eq_left s] at nr ⊢
      unfold Fits at nl nr ⊢
      simp only [touched,decide_eq_true_eq,s,true_and,←u.2.2]
      omega
    have eq:R=L:=by simp [R,L,target,s]
    simp [eq,touched,s];rw [show L+ -L=0 by omega];exact ⟨fits_zero,rfl⟩
  have d:Eval h ρ delta (L+ -1*R) 124:=
    .add (.load (a.literal _ (by decide)) (a.literal _ (by decide)) e)
      (.mul (var_read a.neg) (.load (a.literal _ (by decide)) r e) neg) valid.1
  by_cases y:touched g i=true
  · rw [y]
    exact .no d (valid.2.mpr y) (var_read a.one)
  have z : L+ -1*R=0:=Classical.byContradiction (fun ne=>y (valid.2.mp ne))
  rw [z] at d
  rw [Bool.eq_false_iff.mpr y]
  exact .yes d .zero

#print axioms compare
end Double
end WordRAM.Native.Low32.Chrono
