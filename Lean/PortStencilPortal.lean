import StencilFull
import PortMicro
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
An embedded, relocatable call for sparse-plus-low-rank materialization.
Caller-owned index registers start at H=StencilPort.header; no spill
area there is used. The return jump fits in the same rebuild tariff.
The generic `paid` lemma also covers descriptor reinitialization when
appended to the materializer and billed at its larger proven rate.
-/
namespace PortStencilPortal
open Lean.Grind StencilCode RollKernel ParityCode ParityRectRun
open RollCode (Tape pack jumpTo)
variable {F P : Type} {n k : Nat}

def site (b : Cmd) (pc ret : Nat) := emit b pc ++ [Inst.jump ret]
def wrap (b : Cmd) (ret : Nat) (before after : Program) :=
  before ++ site b ((PortController.program []).length+before.length) ret ++ after

theorem wrap_eq (b : Cmd) (ret : Nat) (before after : Program) :
    PortController.program (wrap b ret before after) =
      let front := PortController.program [] ++ before
      front ++ site b front.length ret ++ after := by
  change PortController.program [] ++ _ = _
  simp only [wrap,List.length_append,List.append_assoc]

theorem pay (hn : 0<n) (R c deg : Nat) (bill : PhaseMachine.Bill)
    (hc : 0<c) (count : 0<bill.rebuilds) :
    1+R ≤ PortBill.cost bill (PortFuel.prices n c deg R) := by
  rw [PortFuel.scale]
  have pos : 0<PortAdaptive.factor c deg n :=
    Nat.mul_pos hc (Nat.pow_pos (Nat.succ_pos _))
  apply Nat.le_trans _ (Nat.le_mul_of_pos_left _ pos)
  have sq : 0<(PortBill.physical n)^2 := Nat.pow_pos (Nat.mul_pos (by decide : 0<64) hn)
  have step : 1+R ≤ (PortBill.physical n)^2+R := by omega
  have res := Nat.le_trans step (Nat.le_mul_of_pos_left _ count)
  simp only [PortBill.cost,PhaseMachine.Bill.price,PortBill.rent] at *
  omega

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem call {b : Cmd} {R : Nat} (ret : Nat) (sc : Scalars P) (input : Input F P)
    (ctrl : Ctrl F P) (front back : Program) {x y : Tape F} (e : Runs b x y R) :
    ∃ j, Segment (code (front ++ site b front.length ret ++ back) sc input)
      (pack ctrl x front.length) (pack ctrl y ret) j ∧ j ≤ 1+R := by
  obtain ⟨j,g,le⟩ := bounded sc input e ctrl front (Inst.jump ret :: back)
  let tailAt := front ++ emit b front.length
  have jump := jumpTo sc input tailAt back ctrl y ret
  have len : tailAt.length=front.length+size b := by
    unfold tailAt
    rw [List.length_append,StencilCode.length]
  rw [len] at jump
  have cont : Segment (code (tailAt ++ Inst.jump ret::back) sc input)
      (pack ctrl y (front.length+size b)) (pack ctrl y ret) 1 := .go jump (.stay _)
  refine ⟨1+j,?_,by omega⟩
  simpa only [site,tailAt,List.append_assoc,List.cons_append,List.nil_append] using
    PortController.join g cont

theorem paid {b : Cmd} {R : Nat} (hn : 0<n) (ret c deg : Nat) (hc : 0<c)
    (bill : PhaseMachine.Bill) (count : 0<bill.rebuilds)
    (sc : Scalars P) (input : Input F P) (ctrl : Ctrl F P) (before after : Program)
    {x y : Tape F} (e : Runs b x y R) :
    ∃ j, Segment (PortController.step (wrap b ret before after) sc input)
      (pack ctrl x ((PortController.program []).length+before.length)) (pack ctrl y ret) j ∧
      j ≤ PortBill.cost bill (PortFuel.prices n c deg R) := by
  obtain ⟨j,g,le⟩ := call ret sc input ctrl (PortController.program [] ++ before) after e
  exact ⟨j,by simpa only [PortController.step,wrap_eq,List.length_append] using g,
    Nat.le_trans le (pay hn R c deg bill hc count)⟩

theorem materialize (a : Recipe .rect (2*k) (4*k+1)) (hn : 0<n)
    (ret c deg : Nat) (hc : 0<c) (bill : PhaseMachine.Bill) (count : 0<bill.rebuilds)
    (sc : Scalars P) (input : Input F P) (ctrl : Ctrl F P) (before after : Program)
    {x : Tape F} {s : FiveStore.Store F}
    (p : StencilPort.Entry a.tab s (64*n) (FiveBound.width n) x) :
    ∃ y j, Segment (PortController.step (wrap (StencilFull.cmd a) ret before after) sc input)
      (pack ctrl x ((PortController.program []).length+before.length)) (pack ctrl y ret) j ∧
      j ≤ PortBill.cost bill (PortFuel.prices n c deg (StencilFull.fee a (64*n))) ∧
      StencilFull.Materialized a.tab s (64*n) x y := by
  have padded : FiveBound.width n ≤ TensorAVZ.middle .rect (64*n) :=
    FiveBound.width_iff.mpr (Nat.le_trans (by omega) (FiveBound.width_cover (64*n)))
  obtain ⟨y,e,out⟩ := StencilFull.run a (by omega) padded p
  obtain ⟨j,g,le⟩ := paid hn ret c deg hc bill count sc input ctrl before after e
  exact ⟨y,j,g,le,out⟩

#print axioms wrap_eq
#print axioms pay
#print axioms call
#print axioms paid
#print axioms materialize
end PortStencilPortal
