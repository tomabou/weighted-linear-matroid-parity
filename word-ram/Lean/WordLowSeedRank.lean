import WordLowSeedOp
import WordBootProgram
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {X Y : Lex P}
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}

namespace Seed
open PortController (span totalColumns)
open SinglePortStart PortEvent PortPivot
open PortChart (Job)
open ParityPriceDigits (count)
variable {J : Job F P} {T : TensorBlocks.Table} {y : Ctrl F P}


variable {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {file : File b} {code : List Code}
open Write

open PortController (slot loc Written)
open WordBootAuxCPU (atPC)
open WordBootGate (sample save)
open WordBootRow (Position)
variable {loop done p q z : Nat}

theorem writtenStart (J : Job F P) : Written J.sc J.u J.x (grand J.u) := J.start.start.prices

theorem auxRank (hi : i<J.u.m) (hj : j<ParityPriceDigits.count J.u) :
    ((gap J.u J.x i j)+(gap J.u J.x i j)).aux ≤ (score J.u J.x J.d).aux ↔ J.d.top≤i := by
  have p := writtenStart J
  have o := J.offer
  have lj := o.line
  have lt := o.down
  have cap (a : Nat) (ha : a<J.u.m) : ParityPriceDigits.count J.u + a < grand J.u := by unfold grand;omega
  let v := PortEvent.digit J.x
  change (v j - v (ParityPriceDigits.count J.u+i)) + (v j - v (ParityPriceDigits.count J.u+i)) ≤
    (v J.d.line - v (ParityPriceDigits.count J.u+J.d.top)) + (v J.d.line - v (ParityPriceDigits.count J.u+J.d.mate)) ↔ _
  by_cases top : J.d.top≤i
  · have m := posDigit p (j:=J.d.line) (by unfold grand;omega)
    have q := fourDigits p (cap _ hi) (a:=j) (b:=j)
      (c:=ParityPriceDigits.count J.u+J.d.mate) (d:=j) (by omega) (by omega) (by omega) (by omega)
    have r := posDigit p (j:=j) (by unfold grand;omega)
    have u : v (ParityPriceDigits.count J.u+J.d.top) ≤ v (ParityPriceDigits.count J.u+i) := by
      cases Nat.eq_or_lt_of_le top with
      | inl e => rw [e];exact Std.le_refl _
      | inr l => exact Std.le_of_lt (lessDigit p (cap _ hi) (by omega))
    unfold v at *
    grind
  have q := fourDigits p (cap _ o.row) (a:=J.d.line) (b:=J.d.line)
    (c:=ParityPriceDigits.count J.u+i) (d:=ParityPriceDigits.count J.u+i) (by omega) (by omega) (by omega) (by omega)
  have m := posDigit p (cap _ o.col)
  have r := posDigit p (j:=j) (by unfold grand;omega)
  unfold v at *
  grind

theorem gapRank (hi : i<J.u.m) (hj : j<ParityPriceDigits.count J.u) :
    gap J.u J.x i j ≤ PortLaunch.stamp J ↔
    J.x.value (PortController.slot j) ≤ J.x.value (PortController.slot J.d.line) ∧
    (J.x.value (PortController.slot J.d.line) ≤ J.x.value (PortController.slot j) → J.d.top≤i) := by
  have eq : gap J.u J.x i j ≤ PortLaunch.stamp J ↔
      gap J.u J.x i j + gap J.u J.x i j ≤ score J.u J.x J.d := by
    have halves : PortLaunch.stamp J + PortLaunch.stamp J = score J.u J.x J.d :=
      clock_eq _ _ _ _
    grind
  rw [eq,ParityPrice.compare,auxRank hi hj]
  let w (k) := J.x.value (PortController.slot k)
  let v (t) := w (ParityPriceDigits.count J.u+t)
  have p := writtenStart J
  have a : v i = v J.d.top := (common p hi).trans (common p J.offer.row).symm
  have b : v i = v J.d.mate := (common p hi).trans (common p J.offer.col).symm
  change (w j-v i + (w j-v i) ≤ w J.d.line-v J.d.top + (w J.d.line-v J.d.mate)) ∧
    ((w J.d.line-v J.d.top + (w J.d.line-v J.d.mate)) ≤ w j-v i + (w j-v i) → _) ↔
    w j≤w J.d.line ∧ (w J.d.line≤w j → _)
  grind

def accept (J : Job F P) (i j : Nat) : Prop := gap J.u J.x i j ≤ PortLaunch.stamp J
instance (J : Job F P) (i j : Nat) : Decidable (accept J i j) := by unfold accept;infer_instance

def mass (h : Mem b) (j : Nat) := get h .digit j 0 0

structure Weights (J : Job F P) (h : Mem b) : Prop where
  order : ∀ j<ParityPriceDigits.count J.u, ∀ l<ParityPriceDigits.count J.u,
    mass h j ≤ mass h l ↔ J.x.value (PortController.slot j)≤J.x.value (PortController.slot l)
  room : ∀ j<ParityPriceDigits.count J.u, ∀ l<ParityPriceDigits.count J.u, Fits b (mass h j - mass h l)

theorem Weights.accepts (bank : Weights J h) (hi : i<J.u.m) (hj : j<ParityPriceDigits.count J.u) :
    accept J i j ↔ mass h j - mass h J.d.line < 0 ∨
      mass h j - mass h J.d.line = 0 ∧ (J.d.top:Int)-i ≤ 0 := by
  unfold accept
  rw [gapRank hi hj,←bank.order j hj _ J.offer.line,←bank.order _ J.offer.line j hj]
  omega

#print axioms Weights.accepts
end Seed
end WordRAM.Native.Low32
