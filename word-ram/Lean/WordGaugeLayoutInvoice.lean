import WordGaugeLayoutComplete
import WordGaugeBitmapTransition
import WordFieldContactCardLap
namespace WordRAM.FieldCPU.ContactSeed.Invoice
open Lean.Grind ParityCode RollKernel
open PortBill (physical)
open FiveBound (width)
open StencilPort (header)
open TensorBlocks (Table)
open PortGauge
open ContactPeel (bitmapCost installedNumericFee boundConstant)
open PortChart.Exit.RoundState.Rotor (Cursor)
open WordRelative.Source (contactAt after Reach)
open WordRAM.Native.Low32.Chrono.Tint.Alumni
set_option maxRecDepth 8600
set_option maxHeartbeats 980000
set_option linter.unusedSectionVars false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {T:TensorBlocks.Table} {c:Cursor sc u}
  {n l j d N L R:Nat} {a:Recipe .rect (2*l) (4*l+1)}

open PortController (grand)

open WordRAM.Native.Consult.Track (preFee)
open WordRAM.Native.Low32.Chrono.Tint.Archive (count)
def carryRate (t:TensorBlocks.Table):=400000*(header t+1)+410000*4096

/-- Including the leading cache fence, ordinary controls and Raw, both relay
  transfers, every 7-word card and full N-bit mask, and deterministic
  History renewal. No rank or image parameter is hidden in this rate. -/
def carry (T:TensorBlocks.Table) (c:Cursor sc u):=
  preFee u.n+2*Flag.Layout.allowance T u.n+(20+99*physical u.n+count c*CardWords.fee (physical u.n))+1+176+348+(43+(physical u.n-(after c).book.cs.length)*87)
theorem carry_bound (legal:u.Legal) (next:Reach T sc u (after c)):
    carry T c≤carryRate T*unitCost u.n:=by
  have hn:=Nat.lt_of_lt_of_le legal.1 legal.2.1
  obtain ⟨pos,dim,_,sq⟩:=one hn
  have wt:=Nat.le_mul_of_pos_right (physical u.n) pos
  have p:0<unitCost u.n:=Nat.lt_of_lt_of_le (Nat.mul_pos hn hn) dim
  have lt:=Nat.le_mul_of_pos_right (header T+1) p
  have line:=Nat.mul_le_mul_right (CardWords.fee (physical u.n)) ((counts legal next).2.2.2.1)
  unfold CardWords.fee at line
  rw [Nat.mul_add (physical u.n),Nat.mul_left_comm (physical u.n) 193] at line
  unfold carry preFee Flag.Layout.allowance carryRate CardWords.fee
  rw [Nat.add_mul (400000*(header T+1)),Nat.mul_assoc 400000,Nat.mul_assoc 410000]
  omega

#print axioms carry_bound
end WordRAM.FieldCPU.ContactSeed.Invoice
