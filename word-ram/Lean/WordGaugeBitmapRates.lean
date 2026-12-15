import WordGaugeBitmapPayment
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

def unitCost (n:Nat):=n*n*width n

theorem one (hn:0<n):0<physical n ∧ n*n≤unitCost n ∧
    physical n*physical n*width n=4096*unitCost n ∧ physical n*physical n≤4096*unitCost n:=by
  have w:=FiveBound.width_pos hn
  have M:n*n≤unitCost n:=Nat.le_mul_of_pos_right _ w
  refine ⟨by unfold physical;omega,M,by unfold physical unitCost;ring,?_⟩
  rw [show physical n*physical n=4096*(n*n) by unfold physical;ring]
  exact Nat.mul_le_mul_left _ M

def rollFactor (t:TensorBlocks.Table):=4096*(StencilPivotBuild.price t+516)
theorem roll (t:TensorBlocks.Table) (n:Nat):Reroll.cost t n=rollFactor t*unitCost n:=by
  unfold Reroll.cost physical rollFactor unitCost;ring

def rebaseFactor (t:TensorBlocks.Table):=4096*344+rollFactor t
theorem rebase (t:TensorBlocks.Table) (hn:0<n):rebaseFee t n+11≤rebaseFactor t*unitCost n:=by
  obtain ⟨p,_,_,q⟩:=one hn
  have h:=Nat.le_mul_of_pos_right (physical n) p
  unfold rebaseFee mapSetupFee mapFee rebaseFactor
  rw [Nat.add_mul,roll, Nat.add_mul (4096*344),Nat.mul_assoc 13]
  omega

def bitmapFactor (t:TensorBlocks.Table) := 800*4096*(5*(header t+8)+1124)+4300
theorem bitmap (t:TensorBlocks.Table) (hn:0<n) (le:L≤physical n):
    bitmapCost t (physical n) (width n) L≤bitmapFactor t*unitCost n:=by
  let w:=width n
  let bf:=5*(header t+8)+1124
  have h:0<w:=FiveBound.width_pos hn
  obtain ⟨p,q,_,_⟩:=one hn
  have probe:PeelProbe.fee t w≤bf*w:=by
    unfold PeelProbe.fee StencilRawRead.cost StencilRead.cost bf
    rw [Nat.add_mul];have:=Nat.le_mul_of_pos_right (5*(header t+8)) h;omega
  have sz:(L+1)^2≤4*physical n*physical n:=by
    have e:L+1≤2*physical n:=by omega
    have g:=Nat.pow_le_pow_left e 2
    rwa [show (2*physical n)^2=4*physical n*physical n by ring] at g
  have m:=Nat.mul_le_mul (Nat.mul_le_mul_left 200 sz) probe
  rw [show (200*(4*physical n*physical n))*(bf*w)=800*4096*bf*unitCost n by
    unfold w physical unitCost;ring] at m
  have n₁:=Nat.le_mul_of_pos_right n hn
  have ls:physical n≤64*unitCost n:=Nat.mul_le_mul_left 64 (Nat.le_trans n₁ q)
  unfold bitmapCost PortBitmapCompact.fee PortPeelLead.fee bitmapFactor
  rw [Nat.add_mul (800*4096*_)]
  change _+(200*(L+1)^2*PeelProbe.fee t w+_+_)≤800*4096*bf*unitCost n+_
  omega

theorem seed (p:0<N) (rl:L≤N) (rd:d≤N):
    PortTwin.Seed.total N L d≤307*(N*N):=by
  have h:=Nat.le_mul_of_pos_right N p
  have z:=Nat.mul_le_mul_right (8*N+16) rl
  have e:=Nat.mul_le_mul_right (31*N+29) rd
  rw [Nat.mul_add N,Nat.mul_left_comm N] at z e
  unfold PortTwin.Seed.total PortTwin.Seed.readFee PortTwin.Seed.streamFee PortTwin.Seed.cost
  omega

#print axioms bitmap
#print axioms seed
#print axioms rebase
end WordRAM.FieldCPU.ContactSeed.Invoice

