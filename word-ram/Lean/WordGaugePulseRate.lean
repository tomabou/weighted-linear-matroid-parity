import WordTurnNumeric
import WordGaugeDirectRoom
import WordGiftBank

/- Exact phase transition address and time arithmetic, separating the
   recipe-dependent address polynomial from the paid exponent. -/
namespace WordRAM.FieldCPU.ContactSeed.Invoice
open Lean.Grind RollKernel
open PortBill (physical)
open WordAudit.Clock.Agenda.Send
open _root_.WordRAM.Native.Consult.Track.Flow

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
variable {n k z j b : Nat}

def postCount (N:Nat) := Bank.price [⟨20,false,.reg .ti⟩,⟨21,false,.reg .tj⟩] N

def heatCost (T:TensorBlocks.Table) (n:Nat) := 142*physical n+16+PortGauge.Reroll.cost T n

def repairs (T:TensorBlocks.Table) (E n:Nat) :=
  15+190*physical n+postCount (physical n)+heatCost T n+
    710000*(physical n+1)*(physical n+1)+(259+132*physical n)+E

def repairScale (T:TensorBlocks.Table) (E:Nat) := rollFactor T+(4000000000+E)

theorem repairsBound (T:TensorBlocks.Table) (E:Nat) (hn:0<n):
    repairs T E n ≤ repairScale T E*unitCost n:=by
  have m:=one hn
  have p:n≤unitCost n:=(Nat.le_mul_of_pos_right _ hn).trans m.2.1
  have pos:0<unitCost n:=Nat.lt_of_lt_of_le hn p
  have w:physical n≤64*unitCost n:=Nat.mul_le_mul_left 64 p
  have sq:=m.2.2.2
  have e:=Nat.le_mul_of_pos_right E pos
  unfold repairs repairScale heatCost
  rw [roll, Nat.add_mul (rollFactor T),Nat.add_mul 4000000000]
  have post:postCount (physical n) = 2+15*(physical n+1)+(2+15*(physical n+1)+1):=rfl
  rw [post,Nat.mul_assoc 710000,Nat.mul_add (physical n+1) (physical n) 1,
    Nat.mul_one,Nat.add_mul (physical n) 1,Nat.one_mul]
  omega

theorem repairsPower (T:TensorBlocks.Table) (E k:Nat) (hn:0<n):
    repairs T E n^(2*k) ≤ (repairScale T E*2)^(2*k)*n^(5*k+1):=by
  have h:=FiveBound.base_power hn k
  rw [Nat.pow_two n] at h
  apply Nat.le_trans (Nat.pow_le_pow_left (repairsBound T E hn) _)
  rw [Nat.mul_pow,Nat.mul_pow (repairScale T E) 2, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by omega))))

def roundScale (a:Recipe .rect (2*k) (4*k+1)) (d A E:Nat) :=
  2*max (2*max (High.timeConst a A) (scale a d)) (repairScale a.tab E*2)

theorem roundPower (a:Recipe .rect (2*k) (4*k+1)) (d A E:Nat) (hk:0<k) (hn:0<n):
    (High.time a A n+budget a d n+repairs a.tab E n)^(2*k) ≤ roundScale a d A E^(2*k)*n^(5*k+1):=
  High.plus_power (High.plus_power (High.timePower a hk hn A) (cap_power a d hn))
    (repairsPower a.tab E k hn)

def advance (a:Recipe .rect (2*k) (4*k+1)) (d A E size n:Nat) :=
  High.space a A n+size+roomCap a d*(n+2)^5+repairs a.tab E n

def advanceConst (a:Recipe .rect (2*k) (4*k+1)) (d A E size:Nat) :=
  High.spaceConst a A+size+roomCap a d+repairScale a.tab E

theorem advance_eq (a:Recipe .rect (2*k) (4*k+1)) (d A E size n z:Nat):
    margin a d (z+High.space a A n) size n + repairs a.tab E n = z+advance a d A E size n:=by
  unfold advance margin
  omega

theorem advanceBound (a:Recipe .rect (2*k) (4*k+1)) (d A E size:Nat) (hn:0<n):
    advance a d A E size n ≤ advanceConst a d A E size*(n+2)^5:=by
  have m:0<n+2:=by omega
  have p:unitCost n≤n^3:=by
    rw [Nat.pow_succ, Nat.pow_two]
    exact Nat.mul_le_mul_left _ (FiveBound.width_le hn)
  have grow (j:Nat) (hj:j≤5):n^j≤(n+2)^5:=
    (Nat.pow_le_pow_left (show n≤n+2 by omega) _).trans (Nat.pow_le_pow_right m hj)
  have sp:High.space a A n≤High.spaceConst a A*(n+2)^5:=Nat.mul_le_mul_left _ (grow 4 (by decide))
  have re:repairs a.tab E n≤repairScale a.tab E*(n+2)^5:=
    (repairsBound a.tab E hn).trans (Nat.mul_le_mul_left _ (p.trans (grow 3 (by decide))))
  have sz:size≤size*(n+2)^5:=Nat.le_mul_of_pos_right size (Nat.pow_pos m)
  unfold advance advanceConst
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul]
  omega

theorem advanceSmall (a:Recipe .rect (2*k) (4*k+1)) (d A E size:Nat)
    (room:Small b (z+advance a d A E size n)):
    Small b (margin a d (z+High.space a A n) size n) ∧
    Small b (margin a d (z+High.space a A n) size n+heatCost a.tab n+
      710000*(physical n+1)*(physical n+1)+(259+132*physical n)+E):=by
  rw [←advance_eq] at room
  unfold repairs at room
  exact ⟨room.down (by omega),room.down (by omega)⟩
#print axioms roundPower
#print axioms advanceBound
#print axioms advanceSmall
end WordRAM.FieldCPU.ContactSeed.Invoice

