import WordFieldNative
import FiveBoundKernels
namespace WordRAM.FieldCPU
open Ordinary Native ParityCode Lean.Grind ParityRectRun
open Address (price static Bounded)
open RollCode (pack Tape)
set_option maxHeartbeats 2000000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {b f n j k pc : Nat} {sc : Scalars P} {u : Input F P}
  {C : Codec F f} {H : File b} {weights : Ix b→ Word b}
  {x y z : Ctrl F P} {q : List Code} {o : Out b f}
open StencilRelink (Buffer Frame)
open FiveStore (Store Op)
open FiveStoreBudget (tick credit adds forced)
open FiveBill (cells touches)
open RollKernel (Recipe)
open PortBill (physical)
open FiveBound (width)
variable {X Y : Tape F} {N w m D ret : Nat} {S T : FiveStore.Store F} {op : Op F}
  {front back : List Code} {a : Recipe .rect (2*k) (4*k+1)}

open PortBill (resetLimit ceiling rent cost)
open FiveBound (phase)
variable {es : List (Op F)} {r i g : Nat}

def receipt (a : Recipe .rect (2*k) (4*k+1)) (m : Nat) (es : List (Op F)) (j r : Nat) :=
  adds es*(StencilEdit.factor a.tab*(physical m*width m)+1) +
  touches es*(StencilShearLoop.factor a.tab*width m+1) +
  j*(StencilRepeat.fee a (physical m)+256*(physical m)^2) +
  r*(StencilRawRead.cost a.tab (width m)+1)

omit [Field F] [DecidableEq F] in
theorem receipt_cons :
    receipt a m (op::es) (i+j) r =
      quoteEdit a (physical m) (width m) op i + receipt a m es j r := by
  simp only [receipt,quoteEdit,adds,touches,List.map_cons,List.sum_cons,Nat.add_mul]
  omega

def scale (a : Recipe .rect (2*k) (4*k+1)) :=
  StencilEdit.factor a.tab+StencilShearLoop.factor a.tab+StencilRawRead.cost a.tab 1+257

theorem units (a : Recipe .rect (2*k) (4*k+1)) (hm : 0<m) :
    StencilEdit.factor a.tab*(physical m*width m)+1 ≤ scale a*(physical m*width m) ∧
    StencilShearLoop.factor a.tab*width m+1 ≤ scale a*width m ∧
    StencilRepeat.fee a (physical m)+256*(physical m)^2 ≤
      scale a*((physical m)^2+StencilRepeat.fee a (physical m)) ∧
    StencilRawRead.cost a.tab (width m)+1 ≤ scale a*width m := by
  have hw := FiveBound.width_pos hm
  have hN : 0<physical m := Nat.mul_pos (by decide) hm
  have hp := Nat.mul_pos hN hw
  refine ⟨?_,?_,?_,?_⟩
  · simp only [scale,Nat.add_mul];omega
  · simp only [scale,Nat.add_mul];omega
  · simp only [scale,Nat.add_mul,Nat.mul_add];omega
  · have h:=Nat.le_mul_of_pos_right (5*(StencilPort.header a.tab+8)) hw
    simp only [scale,StencilRawRead.cost,StencilRead.cost,Nat.add_mul,Nat.mul_one]
    omega

omit [Field F] [DecidableEq F] in
theorem fee (hm : 0<m) (size : 32*g≤physical m)
    (ranks : adds es≤56*g) (spray : touches es≤384*(g*g))
    (clock : j*width m≤56*g) (calls : r≤59*(physical m)^2) :
    receipt a m es j r ≤ (scale a*2000000)*phase m (width m) (StencilRepeat.fee a (physical m)) 0 := by
  have ranks' : adds es≤4*physical m := by omega
  have scans : touches es + r ≤60*(physical m)^2 := by
    have h:=Nat.pow_le_pow_left size 2
    rw [Nat.mul_pow,Nat.pow_two g] at h
    omega
  have resets : j≤resetLimit m := by
    have h : j≤4*physical m/width m :=
      (Nat.le_div_iff_mul_le (FiveBound.width_pos hm)).mpr (by omega)
    unfold resetLimit;omega
  let z : PhaseMachine.Bill := ⟨touches es+r,adds es,j,0⟩
  have ok : z.LE (ceiling m) := ⟨scans,ranks',resets,Nat.zero_le _⟩
  rw [Nat.mul_assoc (scale a)]
  apply Nat.le_trans _ (Nat.mul_le_mul_left (scale a) (PortBill.charge hm ok _))
  obtain ⟨ca,cb,cc,cd⟩:=units a hm
  apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_left (adds es) ca)
      (Nat.mul_le_mul_left (touches es) cb))
    (Nat.mul_le_mul_left j cc)) (Nat.mul_le_mul_left r cd))
  simp only [cost,z,rent,PhaseMachine.Bill.price,Nat.zero_mul,Nat.add_zero,Nat.add_mul,Nat.mul_add]
  exact Nat.le_of_eq (by ac_rfl)

def coeff (a : Recipe .rect (2*k) (4*k+1)) :=
  (scale a*2000000)*4*2*max 1 (2*StencilRepeat.coeff a 64)

theorem power (a : Recipe .rect (2*k) (4*k+1)) (hm : 0<m) (t : Nat)
    (h : t≤(scale a*2000000)*phase m (width m) (StencilRepeat.fee a (physical m)) 0) :
    t^(2*k)≤(coeff a)^(2*k)*m^(5*k+1) := by
  let L:=StencilRepeat.fee a (physical m)/m^2+1
  have q : L^(2*k)≤(max 1 (2*StencilRepeat.coeff a 64))^(2*k)*m :=
    FiveBoundKernels.quotient hm (Nat.pow_pos hm)
      (FiveBoundKernels.rectangular (StencilRepeat.rate a (by decide:0<64) hm))
  have est := FiveBound.priced (n:=m) (S:=0) hm (show 0<L from Nat.succ_pos _)
    (FiveBoundKernels.fit (a:=StencilRepeat.fee a (physical m)) (Nat.pow_pos hm)) (Nat.zero_le _)
  have le := Nat.le_trans h (Nat.mul_le_mul_left (scale a*2000000) est)
  apply Nat.le_trans (Nat.pow_le_pow_left le (2*k))
  rw [Nat.mul_pow,Nat.mul_pow 4,Nat.mul_pow (m^2*width m)]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (FiveBound.base_power hm k) q)))
  rw [Nat.pow_succ m (5*k)]
  simp only [coeff,Nat.mul_pow]
  exact Nat.le_of_eq (by ac_rfl)

#print axioms receipt_cons
#print axioms fee
#print axioms power
end WordRAM.FieldCPU
