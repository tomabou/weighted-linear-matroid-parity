import WordGaugeBitmapCharges
import WordGaugeDeckTariff
import WordGaugeClassTariff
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
open WordRAM.Native.Low32.Chrono.Tint.Archive (count size)
open WordRAM.Native.Low32.Flat.Main (degree)
open WordRAM.Native.Low32.Flat (axes)
def priceFactor (d:Nat):=(500800+8*degree d)*4096

theorem setup (legal:u.Legal) (next:Reach T sc u (after c)) (d:Nat):
    initialPrice c d≤priceFactor d*unitCost u.n:=by
  obtain ⟨ok,_,_,_,_,live⟩:=next.authorized
  have le:(axes (after c)).length≤6*grand u:=(ok.state.bounded live).2
  have eq:(axes (after c)).length=2*(grand u+(after c).book.cs.length):=
    PortChart.Exit.RoundState.countAxes ok.state.mounted.st ok.state.even
  have init:=WordRAM.GaugeRelocated.stageBound (d:=d) le (by omega)
  obtain ⟨p,g,_⟩:=WordAudit.sizes legal
  have m:grand u+1≤physical u.n:=by omega
  have h:=(one (Nat.lt_of_lt_of_le legal.1 legal.2.1)).2.2.2
  rw [priceFactor,Nat.mul_assoc]
  exact init.trans (Nat.mul_le_mul_left _ ((Nat.mul_le_mul m m).trans h))

def deckFactor (t:TensorBlocks.Table) (d:Nat):=
  priceFactor d + (11000+78*header t)*4096

theorem decks (legal:u.Legal) (next:Reach T sc u (after c)) (d coeff pow R:Nat):
    contactFee T c d coeff pow R≤deckFactor T d*unitCost u.n+
      PortAdaptive.factor coeff pow u.n*((532480+129*R)*unitCost u.n):=by
  let N:=physical u.n
  have n:=Nat.lt_of_lt_of_le legal.1 legal.2.1
  have price:=setup legal next d
  obtain ⟨ready,loop⟩:=tariff legal next (Nat.le_refl _)
  have k:count c≤N:=(counts legal next).2.2.2.1
  obtain ⟨p,_,_,sq⟩:=one n
  have N₀:N≤N*N:=Nat.le_mul_of_pos_right N p
  have big:=Nat.mul_le_mul_left (header T) (show 1≤N*N from Nat.le_trans p N₀)
  rw [Nat.mul_one] at big
  have h:=Nat.mul_le_mul k (Nat.add_le_add_right loop 1)
  have e:N*(5000*N+52*header T+1)≤5001*(N*N)+52*(header T*(N*N)):=by
    have ll:=Nat.mul_le_mul_left (header T) N₀
    rw [show N*(5000*N+52*header T+1)=5000*(N*N)+52*(header T*N)+N by ring]
    omega
  have reps:=h.trans e
  have bump:(19+617*N)*N≤636*(N*N):=by
    rw [Nat.add_mul,Nat.mul_assoc];omega
  have unit:=Nat.mul_le_mul_left (11000+78*header T) sq
  unfold contactFee deckFactor
  rw [Nat.add_mul (priceFactor d),Nat.mul_assoc (11000+78*header T)]
  rw [Nat.add_mul 11000, Nat.mul_assoc 78] at unit
  unfold N unitCost at *
  omega

def auxFactor (t:TensorBlocks.Table):=Flag.lead t+Flag.Fresh.lead t+
    (13*header t+65000)+4096*610
theorem flags (legal:u.Legal) (next:Reach T sc u (after c)):
    Signals.cap c+Flag.charge T c+4+Flag.Fresh.fullFee T true c+20+13*grand u≤
      auxFactor T*unitCost u.n:=by
  have n:=Nat.lt_of_lt_of_le legal.1 legal.2.1
  have a:=Flag.invoice legal next
  have b:=Flag.Fresh.invoice legal next
  have r:=Flag.Recover.feeBound (slot:=true) (T:=T) legal
  obtain ⟨p,v,_,sq⟩:=one n
  have n₀:=Nat.le_trans (Nat.le_mul_of_pos_right u.n n) v
  have u₁:=r.trans (Nat.mul_le_mul_left _ n₀)
  have u₂:=a.trans (Nat.mul_le_mul_left _ v)
  have u₃:=b.trans (Nat.mul_le_mul_left _ v)
  have N₀:=Nat.le_mul_of_pos_right (physical u.n) p
  obtain ⟨g,l,_⟩:=WordAudit.sizes legal
  obtain ⟨_,_,s,k,_⟩:=counts legal next
  have mul:=Nat.mul_le_mul (show 190+265*PortController.span u+68*physical u.n≤523*physical u.n by omega) k
  rw [Nat.mul_assoc 523] at mul
  unfold Signals.cap Signals.time Flag.Fresh.fullFee auxFactor
  conv => rhs; rw [Nat.add_mul,Nat.add_mul,Nat.add_mul (Flag.lead _)]
  omega

#print axioms setup
#print axioms decks
#print axioms flags
end WordRAM.FieldCPU.ContactSeed.Invoice

