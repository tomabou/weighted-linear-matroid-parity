import PortChartClose
import PortDriverLink

/-! Final handoff to the original PC22 decoder. The input basis is represented by even-endpoint membership alone; no ordering advice or optimum bit enters the code. It is still necessary to prove terminal optimality independently. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P} {i j k l r c a b : Nat}


open TensorBlocks (Table)
open PortDriverLink (ExitShape)
variable {t : Table} {d : Bid} {B : List Nat}

/-- Canonical order; includes original and penalty pairs, but never a launch pair. -/
def chosen (u : Input F P) (B : List Nat) :=
  (ordinary u).filter (fun e=>decide (e.1 ∈ B))

omit [IntModule P] [LE P] [DecidableLE P] in
theorem Closing.chosen (h : Closing t u x (ParityPriceDigits.count u) y) (b : Tagged t u B x) :
    selected u y.field=PortChart.chosen u B := by
  unfold selected PortChart.chosen
  apply List.filter_congr
  intro e he
  obtain ⟨j,hj,rfl⟩ := ParityPriceDigits.paired u e he
  rw [markAt]
  change decide (y.field j≠0) = decide (2*j∈B)
  exact decide_eq_decide.mpr ((h.data j hj).trans (b j hj))

def toExit (t : Table) (pos : Nat) := (publish t).emit pos ++ [Inst.jump 22]

def commit (t : Table) (before after : Program) :=
  before ++ toExit t (addr before) ++ after

theorem commitEq (t : Table) (before after : Program) :
    program (commit t before after) =
    program before ++ (publish t).emit (addr before) ++ Inst.jump 22 :: after := by
  rw [commit,toExit,progEq,progEq before]
  simp only [List.append_assoc,List.cons_append,List.nil_append]

theorem commitRun (t : Table) (before after : Program) (sc : Scalars P)
    (l : u.Legal) (p : Manifest t u d x) (dim : x.index (StencilPort.header t)=64*u.n)
    (empty : x.result=[]) (pc : x.pc=addr before) (h : Tagged t u B x) :
    ∃ y j, Segment (PortController.step (commit t before after) sc u) x y j ∧
      j ≤ 4000*u.n ∧ ExitShape u y ∧ selected u y.field=chosen u B := by
  have n := Nat.lt_of_lt_of_le l.1 l.2.1
  obtain ⟨y,r,f⟩ := publishRun sc p empty dim n
  have len : (program before).length=addr before := by rw [progEq,List.length_append];rfl
  obtain ⟨j,b,k⟩ := r (program before) (Inst.jump 22 :: after)
  rw [len,show jump x (addr before)=x from by rw [←pc];rfl] at k
  let front := program before ++ (publish t).emit (addr before)
  have g := jumpTo sc u y front after 22
  have al : front.length=addr before+(publish t).size := by
    rw [show front=program before ++ (publish t).emit (addr before) from rfl,
      List.length_append,len,Cmd.length]
  rw [al] at g
  have k' : Segment (code (front ++ Inst.jump 22::after) sc u)
      (jump y (addr before+(publish t).size)) (jump y 22) 1 := .go g (.stay _)
  refine ⟨jump y 22,1+j,?_,?_,⟨rfl,f.width,f.zero,f.count,f.empty⟩,f.chosen h⟩
  · rw [PortController.step,commitEq]
    exact join k k'
  · have cap : count u≤u.n := by
      have m := l.2.1
      unfold count Input.n at *
      omega
    unfold seekFee at b
    omega

end PortChart
