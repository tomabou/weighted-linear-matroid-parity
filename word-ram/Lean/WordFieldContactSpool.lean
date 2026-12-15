import Mathlib.Tactic.Ring
import WordFieldContactSolveApply
import PortChartGaugeSpool

/-! Retain the real pair stream across its consumption and export it
to the historical chart-replay ABI. Both counts below are native
instruction counts; the only rebuilding credit comes from field width. -/
namespace WordRAM.FieldCPU.ContactPeel
open Lean.Grind WordRAM ParityCode RollKernel
open PortChart (queueBase positions tape)
open PortBill (physical)
open FiveBound (width)
open FiveStore (eval)
open TensorBlocks (Table)
open StencilPivotQueue (Pairs)
open PortPivotSeries (Legal)
set_option maxRecDepth 8800
set_option maxHeartbeats 580000
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {u : Input F P} {l : Nat} {t : TensorBlocks.Table} {y : Ctrl F P} {xs : Pairs} {S : FiveStore.Store F}

theorem spool (a : PortPeelABI.Archive t (physical u.n) (StencilStartup.directory t u.n) (queueBase t u) xs (tape y))
    (slots : 5*xs.length+1≤2*physical u.n) :
    PortReplayRun.Spool t u y xs := by
  refine ⟨a.endWord,a.sentinel,a.data,?_⟩
  unfold positions physical at *
  omega

def boundConstant (t : TensorBlocks.Table) (R : Nat) :=
  800*4096*(5*(StencilPort.header t+8)+1124) +4300+
    PortPivotFee.base t*(4096+65*(4096+R))

theorem bitmapApplyBound (a : Recipe .rect (2*l) (4*l+1)) (R : Nat) (hn : 0<u.n)
    (w0 : FiveStore.width S≤width u.n) (maxLen : xs.length≤physical u.n)
    (legal : Legal (physical u.n) (eval S) xs)
    (rect : StencilRepeat.fee a (physical u.n)≤R*(u.n*u.n)) :
    bitmapCost a.tab (physical u.n) (width u.n) xs.length+ContactApply.fee a u.n S xs+3≤
      boundConstant a.tab R*(u.n*u.n*width u.n) := by
  let N:=physical u.n
  let w:=width u.n
  let M:=u.n*u.n*w
  let BF:=5*(StencilPort.header a.tab+8)+1124
  have wp : 0<w := FiveBound.width_pos hn
  have np : 0<N := by unfold N physical;omega
  have nM : u.n≤M := by
    unfold M
    exact (Nat.le_mul_of_pos_right _ hn).trans (Nat.le_mul_of_pos_right _ wp)
  have NM : N≤64*M := Nat.mul_le_mul_left 64 nM
  have n2 := FiveBound.width_cover u.n
  have amount:=PortPivotSeries.budget u.n S xs
  have turns : PortPivotSeries.turns u.n S xs≤65*w := by
    have q : PortPivotSeries.turns u.n S xs*w≤(65*w)*w := by
      have cov := Nat.mul_le_mul_left 64 n2
      rw [Nat.pow_two] at cov
      have w1:=Nat.le_mul_of_pos_right w wp
      change 64*u.n ≤ 64*(w*w) at cov
      unfold physical at maxLen
      change PortPivotSeries.turns u.n S xs*w+_≤_ at amount
      calc
        _ ≤ w+xs.length := by omega
        _ ≤ w*w+64*(w*w) := by omega
        _ = 65*w*w := by ring
    exact Nat.le_of_mul_le_mul_right q wp
  have reset : PortPivotFee.reset a u.n≤(4096+R)*(u.n*u.n) := by
    unfold PortPivotFee.reset PortDispatchLedger.kernel
    have e : (physical u.n)^2=4096*(u.n*u.n) := by unfold physical;ring
    rw [e,Nat.add_mul];omega
  have vol : PortPivotFee.volume a u.n S xs≤(4096+65*(4096+R))*M := by
    change xs.length*(N*w)+PortPivotSeries.turns u.n S xs*PortPivotFee.reset a u.n≤_
    have one := Nat.mul_le_mul_right (N*w) maxLen
    have two := Nat.mul_le_mul turns reset
    change xs.length*(N*w)≤N*(N*w) at one
    rw [show N*(N*w)=4096*M by unfold M N physical;ring] at one
    rw [show (65*w)*((4096+R)*(u.n*u.n))=65*(4096+R)*M by unfold M;ring] at two
    rw [Nat.add_mul]
    omega
  have pivot:=Nat.le_trans (PortPivotFee.all a hn legal) (Nat.mul_le_mul_left _ vol)
  have one : PeelProbe.fee a.tab w≤BF*w := by
    unfold PeelProbe.fee StencilRawRead.cost StencilRead.cost BF
    rw [Nat.add_mul]
    have := Nat.le_mul_of_pos_right (5*(StencilPort.header a.tab+8)) wp
    omega
  have sz : (xs.length+1)^2≤4*N*N := by
    have e : xs.length+1≤2*N := by change xs.length≤N at maxLen;omega
    have h := Nat.pow_le_pow_left e 2
    rwa [show (2*N)^2=4*N*N by ring] at h
  have peel : 200*(xs.length+1)^2*PeelProbe.fee a.tab w≤(800*4096*BF)*M := by
    have m := Nat.mul_le_mul (Nat.mul_le_mul_left 200 sz) one
    rw [show (200*(4*N*N))*(BF*w)=800*4096*BF*M by unfold N M physical;ring] at m
    exact m
  have fixed : 39*N+23+13*N+30+StencilPivotFetch.fee N+1+3≤4300*M := by
    unfold StencilPivotFetch.fee
    omega
  unfold boundConstant bitmapCost PortBitmapCompact.fee PortPeelLead.fee ContactApply.fee
  change 39*N+23+(200*(xs.length+1)^2 * PeelProbe.fee a.tab w + 13*N+30)+
      (StencilPivotFetch.fee N+PortPivotLoop.duration a u.n S xs+1)+3 ≤ _
  have eq :
      (800*4096*BF +4300+PortPivotFee.base a.tab*(4096+65*(4096+R)))*M =
      (800*4096*BF)*M +4300*M+PortPivotFee.base a.tab*((4096+65*(4096+R))*M) := by ring
  change _≤(800*4096*BF +4300+PortPivotFee.base a.tab*(4096+65*(4096+R)))*M
  rw [eq]
  omega

#print axioms spool
#print axioms bitmapApplyBound
end WordRAM.FieldCPU.ContactPeel
