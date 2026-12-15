import WordFieldDonorLoop
import WordFieldContactSettle

/-! Turn the scan's genuine result into the exact field pivot arguments
without rewriting or supplying a selected row/column. -/
namespace WordRAM.FieldCPU.DonorScan
open Lean.Grind WordRAM Ordinary Native ParityCode ParityRectRun
open PortGauge.Seek (Query Window Fixed)
open PortClip (Live)
open PortBill (physical)
open FiveBound (width)

set_option maxRecDepth 8400
set_option maxHeartbeats 1850000
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {q : Query P} {x y : Ctrl F P} {S : FiveStore.Store F}
  {i n : Nat}

theorem rawBankKeep (w : Window x y) (a : RawBank u q x) : RawBank u q y := by
  have e := w.keep 27 (by unfold Fixed;omega)
  refine ⟨(w.keep _ (by unfold Fixed;omega)).trans a.tip,by rw [e]; exact a.addr,⟨?_,?_⟩,
    (w.keep _ (by unfold Fixed;omega)).trans a.rev,(w.keep _ (by unfold Fixed;omega)).trans a.zero⟩
  · change 27≤y.index 27
    have l:=a.addr
    omega
  intro j le
  change y.index (y.index 27+j)=_
  have l:=a.addr
  rw [e,w.keep _ (by unfold Fixed;omega)]
  exact a.bits.data _ le

theorem observedInputs (a : RawBank u q x) (win : Window x y) (o : Observed q S i y) :
    PortGauge.Inputs u q.mask q.rev (q.left i) (q.right i) y :=
  let k:=rawBankKeep win a
  ⟨k.bits,o.row,o.col,k.rev,k.zero⟩

theorem foundInputs (a : RawBank u q x) (win : Window x y)
    {is : List Nat} (select : is.find? (q.hit S)=some i)
    (seen : ∀j,is.find? (q.hit S)=some j→Observed q S j y) :
    PortGauge.Inputs u q.mask q.rev (q.left i) (q.right i) y :=
  observedInputs a win (seen i select)

#print axioms foundInputs
end WordRAM.FieldCPU.DonorScan
