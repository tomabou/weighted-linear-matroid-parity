import WordFieldTariff
/-! Charge a width-triggered reset exclusively to the previously appended
updates. No knowledge of the pending trigger, no prepaid n² per edit. -/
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

def reset (a : Recipe .rect (2*k) (4*k+1)) (m : Nat) :=
  StencilRepeat.fee a (physical m)+256*(physical m)^2

def reserve (a : Recipe .rect (2*k) (4*k+1)) (m : Nat) := reset a m/width m + 1

def bank (a : Recipe .rect (2*k) (4*k+1)) (m : Nat) (S : FiveStore.Store F) :=
  FiveStore.width S * reserve a m

def install (a : Recipe .rect (2*k) (4*k+1)) (m : Nat) :=
  StencilEdit.factor a.tab*(physical m*width m)+1

def spray (a : Recipe .rect (2*k) (4*k+1)) (m : Nat) :=
  StencilShearLoop.factor a.tab*width m+1

def inspect (a : Recipe .rect (2*k) (4*k+1)) (m : Nat) :=
  StencilRawRead.cost a.tab (width m)+1

def rate (a : Recipe .rect (2*k) (4*k+1)) (m : Nat) :=
  4*(install a m+reserve a m)+physical m*spray a m+48*physical m*inspect a m

theorem amortize (hm : 0<m)
    (widths : j*width m+FiveStore.width T ≤ FiveStore.width S+4*i)
    (rank : adds es≤4*i)
    (shear : touches es≤physical m*i) (read : r≤48*physical m*i) :
    receipt a m es j r + bank a m T ≤ bank a m S + rate a m*i := by
  have paid : j*reset a m + bank a m T ≤ bank a m S + 4*i*reserve a m := by
    have cov : reset a m≤width m*reserve a m := FiveBoundKernels.fit (FiveBound.width_pos hm)
    have lim:=Nat.mul_le_mul_right (reserve a m) widths
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc j] at lim
    exact Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left j cov) (Nat.le_refl _)) lim
  have p:=Nat.mul_le_mul_right (install a m) rank
  have q:=Nat.mul_le_mul_right (spray a m) shear
  have h:=Nat.mul_le_mul_right (inspect a m) read
  rw [Nat.mul_right_comm 4 i] at p paid
  rw [Nat.mul_right_comm (physical m) i] at q
  rw [Nat.mul_right_comm (48*physical m) i] at h
  change adds es*install a m+touches es*spray a m+j*reset a m+r*inspect a m+_≤_
  rw [rate,Nat.mul_add,Nat.add_mul,Nat.add_mul,Nat.add_mul]
  omega

theorem quotient (hm : 0<m) (a : Recipe .rect (2*k) (4*k+1)) :
    4*physical m*reserve a m ≤ resetLimit m*reset a m+4*physical m := by
  have fit : 4*physical m≤resetLimit m*width m := by
    have p:=FiveBoundKernels.fit (a:=4*physical m) (FiveBound.width_pos hm)
    rw [Nat.mul_comm (width m)] at p
    exact Nat.le_trans p (Nat.mul_le_mul_right (width m) (show 4*physical m/width m+1≤resetLimit m by unfold resetLimit;exact Nat.add_le_add_left (by decide) _))
  rw [reserve,Nat.mul_succ]
  apply Nat.add_le_add_right
  apply Nat.le_trans (Nat.mul_le_mul_right _ fit)
  rw [Nat.mul_assoc,Nat.mul_comm (width m)]
  exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

theorem ceilingRate (hm : 0<m) (a : Recipe .rect (2*k) (4*k+1)) :
    physical m*rate a m ≤ 2*((scale a*2000000)*phase m (width m) (StencilRepeat.fee a (physical m)) 0) := by
  obtain ⟨ca,cb,cc,cd⟩:=units a hm
  let R:=StencilRepeat.fee a (physical m)
  let N:=physical m
  have p : 4*N*install a m ≤ scale a*(4*N*(N*width m)) := by
    rw [Nat.mul_left_comm (scale a)];exact Nat.mul_le_mul_left _ ca
  have q : N^2*spray a m ≤ scale a*(N^2*width m) := by
    rw [Nat.mul_left_comm (scale a)];exact Nat.mul_le_mul_left _ cb
  have h : N^2*inspect a m ≤ scale a*(N^2*width m) := by
    rw [Nat.mul_left_comm (scale a)];exact Nat.mul_le_mul_left _ cd
  have t : resetLimit m*reset a m ≤scale a*(resetLimit m*(N^2+R)) := by
    rw [Nat.mul_left_comm (scale a)];exact Nat.mul_le_mul_left _ cc
  have low : 4*N≤4*N*install a m := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have lim : 4*N*reserve a m ≤ resetLimit m*reset a m+4*N:=quotient hm a
  rw [Nat.mul_assoc (scale a)]
  apply Nat.le_trans _ (Nat.mul_le_mul_left 2
    (Nat.mul_le_mul_left (scale a) (PortBill.price_limit hm R)))
  have req : physical m * rate a m =
      4*N*install a m + 4*N*reserve a m + N^2*spray a m + 48*(N^2*inspect a m) := by
    simp only [rate,N,Nat.mul_add,Nat.pow_two];ac_rfl
  rw [req]
  change _≤2*(scale a*(60*N^2*width m+4*N*(N*width m)+resetLimit m*(N^2+R)+_))
  rw [Nat.mul_add (scale a),Nat.mul_add (scale a),Nat.mul_add (scale a),
    Nat.mul_assoc 60,Nat.mul_left_comm (scale a) 60]
  omega

theorem ratePower (hm : 0<m) (a : Recipe .rect (2*k) (4*k+1)) :
    (physical m*rate a m)^(2*k)≤(2*coeff a)^(2*k)*m^(5*k+1) := by
  apply Nat.le_trans (Nat.pow_le_pow_left (ceilingRate hm a) _)
  rw [Nat.mul_pow 2,Nat.mul_pow 2,Nat.mul_assoc (2^(2*k))]
  exact Nat.mul_le_mul_left _ (power a hm _ (Nat.le_refl _))

#print axioms amortize
#print axioms ratePower
end WordRAM.FieldCPU
