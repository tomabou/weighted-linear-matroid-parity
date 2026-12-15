import WordColdBudget
import WordGrowColdDrum
import WordGaugePulseSeed
import WordBootLoading

namespace WordRAM.FieldCPU.ContactSeed.Invoice
open Lean.Grind ParityCode
open Native PortChart.Exit.RoundState.Rotor
open WordRelative.Source
open StencilPort (header)
open PortBill (physical)
open PortController (grand)
open FiveBound (width)
open WordRAM.FieldCPU.Gift.Restore (highWidth)
open WordAudit.Clock.Agenda.Send.High (growth)
open WordRAM.Native.Consult.Track.ColdRows (toll)
open WordRAM.Native.Low32.Chrono.Tint.Alumni.Flag
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {T:TensorBlocks.Table} {x:Sheet F P}

def coldFactor (T:TensorBlocks.Table):=
  500000000+13*header T+(340+Low32.Chrono.Tint.Start.form.rate)*64

def coldBill (T:TensorBlocks.Table) (u:Input F P):=coldFactor T*max 1 u.m*unitCost u.n

theorem coldPower (T:TensorBlocks.Table) (k:Nat) (hn:0<u.n):
    coldBill T u^(2*k) ≤ (coldFactor T*2*max 1 u.m)^(2*k)*u.n^(5*k+1):=by
  have h:=FiveBound.base_power hn k
  rw [Nat.pow_two u.n] at h
  unfold coldBill unitCost
  rw [show coldFactor T*2*max 1 u.m=coldFactor T*max 1 u.m*2 by ring,
      Nat.mul_pow,Nat.mul_pow (coldFactor T*max 1 u.m) 2,Nat.mul_assoc ((coldFactor T*max 1 u.m)^(2*k)) (2^(2*k)) _]
  exact Nat.mul_le_mul_left _ (h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (Nat.le_succ _))))

theorem coldSmall (T:TensorBlocks.Table) (hn:0<u.n) (mn:u.m≤u.n):
    5≤coldBill T u ∧ 6*(u.m/2)+6≤coldBill T u ∧ WordBootLoading.prior u+3≤coldBill T u:=by
  have nn: u.n*u.n≤unitCost u.n := (one hn).2.1
  have mid: u.n≤unitCost u.n := (Nat.le_mul_of_pos_right _ hn).trans nn
  have large : 500000000*unitCost u.n≤coldBill T u:=
    Nat.mul_le_mul_right _ ((show 500000000≤coldFactor T by unfold coldFactor;omega).trans
      (Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) (le_max_left 1 u.m))))
  have dims:=Nat.mul_le_mul_right u.n mn
  have g:u.g≤u.n:=by unfold Input.n;omega
  unfold WordBootLoading.prior
  rw [Nat.mul_assoc 1743]
  omega

theorem coldLarge (en:Enabled T sc u x):
    15100000*(u.m*u.n*u.n*WordAudit.blockWidth (grand u))+
      (80+physical u.n*87+toll T u+Birth.Cold.spent u x+
        Pane.Restart.Plant.fee (physical u.n) (grand u)+1)≤coldBill T u:=by
  let M:=max 1 u.m*unitCost u.n
  have ln:0<u.n:=Nat.lt_of_lt_of_le en.legal.1 en.legal.2.1
  have unit:unitCost u.n≤M:=Nat.le_mul_of_pos_left _
    (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) (le_max_left 1 u.m))
  have nn:u.n*u.n≤M:=(one ln).2.1.trans unit
  have mid:u.n≤M:=(Nat.le_mul_of_pos_right _ ln).trans nn
  have scale:physical u.n≤64*M:=Nat.mul_le_mul_left _ mid
  have pos:0<M:=ln.trans_le mid
  have g:grand u≤2*u.n:=by have h:=en.legal.2.1; unfold grand ParityPriceDigits.count Input.n at *;omega
  have gg:grand u*grand u≤4*(u.n*u.n):=by
    have v:=Nat.mul_le_mul g g
    rw [show 2*u.n*(2*u.n)=4*(u.n*u.n) by ring] at v
    exact v
  have g2:grand u*grand u≤4*M:=gg.trans (Nat.mul_le_mul_left _ nn)
  have w:highWidth u ≤ 2*width u.n:=(growth en.legal).1
  have a:=Nat.mul_le_mul gg w
  rw [show 4*(u.n*u.n)*(2*width u.n)=8*unitCost u.n by unfold unitCost;ring] at a
  have signed:Birth.Cold.spent u x≤50000000*(8*M):=
    (Birth.Cold.budget en).trans (Nat.mul_le_mul_left _ (a.trans (Nat.mul_le_mul_left _ unit)))
  have basis: u.m*u.n*u.n*WordAudit.blockWidth (grand u)≤2*M:=by
    have b:=Nat.mul_le_mul (Nat.mul_le_mul_right u.n (Nat.mul_le_mul_right u.n
      (le_max_right 1 u.m))) w
    rw [show max 1 u.m*u.n*u.n*(2*width u.n)=2*M by unfold M unitCost;ring] at b
    exact b
  have headerCost:=Nat.le_mul_of_pos_right (header T) pos
  have feeCost:=Nat.mul_le_mul_left (340+Low32.Chrono.Tint.Start.form.rate) scale
  rw [←Nat.mul_assoc] at feeCost
  have form:toll T u=
      80+(340+Low32.Chrono.Tint.Start.form.rate)*physical u.n+17+
      (89+13*(header T+8+1+66*physical u.n+grand u)+1)+221+(78*physical u.n+31)+20:=rfl
  rw [Nat.mul_comm (physical u.n) 87,form,coldBill,Nat.mul_assoc (coldFactor T)]
  change _≤coldFactor T*M
  unfold coldFactor Pane.Restart.Plant.fee
  rw [Nat.add_mul _ _ M,Nat.add_mul _ _ M,Nat.mul_assoc 13]
  omega

#print axioms coldPower
#print axioms coldSmall
#print axioms coldLarge
end WordRAM.FieldCPU.ContactSeed.Invoice

