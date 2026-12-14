import PortZeroPC

/-! Fixed zero-before-clock dispatcher. The prelude works at the
actual program counter of the original tracker body. -/
namespace PortZeroPC
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open TensorBlocks (Table)
open StencilPort (header)
open PortLaneColdLaunch (Init cursor middle)
open RollKernel (Recipe)
open PortRecordBank (Trees)
open PortScanTariff (packet)
open PortController (join step)
open PortTracked (body)
open PortZero (axisDesk Hold Checked)
set_option maxHeartbeats 2400000
set_option maxRecDepth 7200
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {x y z : Ctrl F P} {t : Table} {trees : Trees} {D : Job F P} {price : Cmd}
  {prior : PortRosterBootPC.Ready t price D z} {k : Nat}

theorem dispatchPC (a : Recipe .rect (2*k) (4*k+1))
    {prior : PortRosterBootPC.Ready a.tab price D z}
    (h : Init (2*D.N) prior x trees) (wide : 128≤header a.tab)
    (reject ret wake : Nat) (right gap tail : Program) (pc : x.pc=cursor a price) :
    ∃ y i, Segment (step (body a price reject ret (middle a price
      (prefixCode a price wake ++ right)) gap tail) D.sc D.u) x y i ∧
      i≤D.N*packet a.tab D.u.n+3 ∧ Init (2*D.N) prior y trees ∧
      Checked prior trees x y ∧
      y.pc=(if (axisDesk a.tab D z).discover=none then next a price wake else wake) := by
  obtain ⟨v,p,q,one⟩ := check h wide
  obtain ⟨l,e,k⟩ := PortLaneColdPC.segment a price reject ret (site a price) []
    (dispatch wake :: right) gap tail p (by rw [pc,List.length_nil,Nat.add_zero])
  have first : Segment (step (body a price reject ret
      (middle a price (prefixCode a price wake ++ right)) gap tail) D.sc D.u)
      x (jump v (site a price)) l := by
    simpa only [prefixCode,glue,List.nil_append,List.length_nil,Nat.add_zero,
      List.append_assoc,List.cons_append,List.nil_append] using e
  obtain ⟨j,c,b⟩ := branch a price reject ret wake right gap tail D.u D.sc one
  let dest := select v wake (next a price wake)
  have keep := q.kept.trans (jumped v dest)
  have moved := relocate keep h wide
  refine ⟨jump v dest,_,join first c,by omega,moved,⟨moved.1,keep,q.found⟩,?_⟩
  change (if v.index 92=0 then _ else _) = _
  simp only [q.empty]

#print axioms dispatchPC
end PortZeroPC
