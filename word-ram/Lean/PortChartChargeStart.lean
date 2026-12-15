import PortChartLocalExit

/-! Initialize all charge identities from the actual two-word signed bank. Every endpoint used in this argument is proved to lie inside the published memory, including launch mates. -/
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


namespace Exit
open ParityPivotDual (col)
open TensorBlocks (Table)
variable {D : Job F P} {t : Table} {program : Cmd}

theorem bankEq (h : Signed D x) (i : Nat) (hi : i∈ends (graph D.u)) :
    atRAM D.u x i=resumeH D.u D.sc D.x D.d i := by
  rw [graph,fullLabels D.u D.even,List.mem_range] at hi
  have g := h i (Nat.lt_of_lt_of_le hi D.dim)
  rw [ite_eq_left hi] at g
  exact g

theorem bankCol (h : Signed D x) (i : Nat) (hi : i∈ends (graph D.u)) :
    col (phase2 D.u D.d).B (atRAM D.u x) i=
    atPrice D.u D.x (clock D.sc D.u D.x D.d) i := by
  rw [col,bankEq h i hi,resumeH]
  split <;> grind

theorem bankPairs (h : Signed D x) :
    ∀ e∈graph D.u,
      col (phase2 D.u D.d).B (atRAM D.u x) e.1 + col (phase2 D.u D.d).B (atRAM D.u x) e.2 =
        tagged D.sc D.u e := by
  intro e he
  obtain ⟨i,j⟩ := bothEnds he
  rw [bankCol h _ i,bankCol h _ j]
  exact conserved D.even D.stamped _ e he

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem bankDF (h : Signed D x) :
    ∀ i j, (phase2 D.u D.d).M i j≠0 → 0≤atRAM D.u x i+atRAM D.u x j := by
  intro i j nz
  have v := phase2_valid D.win D.stamped D.even
  obtain ⟨p,q⟩ := v.panel _ _ nz
  have m := v.part.mem_iff.mpr (List.mem_append_left _ p)
  have n := v.part.mem_iff.mpr (List.mem_append_right _ q)
  rw [bankEq h i m,bankEq h j n]
  exact (resumeDual D.win D.stamped D.even).feasible i j (.inl ⟨p,q,nz⟩)

theorem start [DecidableEq P] (s : PortTracked.Start t program D x) :
    let Q := phase2 D.u D.d
    Feasible D.sc D.u Q.B Q.N [] [] Q.M (fun _ _=>0) (fun (_ : Nat) _=>false)
      (fun _=>0) [] (atRAM D.u x) :=
  (Logical.fromStart s).flat D.even (bankPairs s.state.fresh.signed) (bankDF s.state.fresh.signed)

#print axioms start
end Exit
end PortChart
