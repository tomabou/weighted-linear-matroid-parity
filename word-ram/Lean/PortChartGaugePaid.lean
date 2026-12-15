import PortChartGaugeDevice
import PortClipCharge

/-! One genuine rank debit and exactly its automatic rebuild count cover both read/scale passes and the compiled dispatcher. Input: physical oriented pivot slots, orientation bit and one polarised Boolean mask. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {i j k l r t b d : Nat}


namespace Exit
open ForestLine.Executable (Book Desk Fork Cutout Clip)
open ParityProgressWitness (height)
open ParityPivotDual (col)
open ParityOptimal (pop_append dummy_price)
variable {a : Desk F P} {mark : Nat → Option Nat} {c : Cutout}

open ParityGuard (Role move)
open ParityShieldPort (depth)
open ForestLine (Touch)
open ForestLine.Executable (Frontline)
variable {w : Books P} {δ : Lex P}

open ForestLine.Executable.Desk (Response)
open ParityGuard (Closed)
open ParityDefect (single defect)
variable {s z y : Frontline F P} {u₁ u₂ : Books P} {response : Response}

namespace Reopen
open ParityConnectGate (Below Laminar)
open ForestLine.Executable (Roster)
variable {g : ForestLine.Executable.Shelf F}

namespace Gauge
open ForestLine.Executable (Shelf)
open ForestLine.CutShear (triangle shifted)
open ParityProjection (perform turn clears)
open ParityTight (sep_symm)
variable {routes : Nat→List Nat} {origin : Lex P} {x y : Nat}

namespace Device
open StencilClipSpec (agrees)
open FiveStore (eval dense Store)
open PortBill (physical)
open FiveBound (width)
variable {A : Nat→Nat→F} {s₀ s₁ : Store F}

open RollKernel (Recipe)
open FiveStoreBudget (credit tick)
open PortClip (Live Returned)
open PortBill (cost)
open PortClipCharge (minimum)
variable {l n c₀ : Nat} {x₀ : Ctrl F P}

def bill (j : Nat) : PhaseMachine.Bill := ⟨0,1,j,0⟩

def tariff (a : Recipe .rect (2*l) (4*l+1)) (n c deg j : Nat) :=
  PortBill.cost (bill j) (PortFuel.prices n c deg (StencilRepeat.fee a (PortBill.physical n)))

theorem pay (a : Recipe .rect (2*l) (4*l+1)) (hn : 0<n) (hc : minimum a≤c₀)
    (deg j : Nat) :
    PortGauge.amount a n j+2 ≤ tariff a n c₀ deg j := by
  have high := PortClipCharge.pay (o:=FiveStore.Op.rank (fun _=> (0 : Nat)) (fun _=>0))
    (bill:=bill j) (j:=j) a hn hc deg rfl ⟨rfl,rfl⟩
  apply Nat.le_trans _ high
  unfold PortClip.normalFee PortClip.cost
  have same : PortGauge.amount a n j=PortClip.amount a n j := rfl
  rw [same]
  omega

theorem paid (a : Recipe .rect (2*l) (4*l+1)) (hc : minimum a≤c₀) (deg : Nat)
    (v : Vault sc u g w) (p : Pivot g w k r) (live : Live a.tab u s₀ x₀)
    (size : ∀i∈g.axes,i<PortBill.physical u.n)
    (pre : agrees g.M (eval s₀) g.rows g.cols)
    (inp : PortGauge.Inputs u (w.sets k) (rotate w k) (first w k r) (second w k r) x₀) :
    ∃ y s₁ j, Runs sc u (PortGauge.cmd a) x₀ y (tariff a u.n c₀ deg j) ∧
      Returned a.tab u s₁ x₀ y ∧
      tick (width u.n) s₀ (packet (eval s₀) w k r)=some (s₁,j) ∧
      agrees (clear g w k r).M (eval s₁) (clear g w k r).rows (clear g w k r).cols ∧
      j*width u.n+FiveStore.width s₁ ≤ FiveStore.width s₀+1 ∧ FiveStore.width s₁<width u.n := by
  obtain ⟨hd,hr,nz⟩ := slots v p
  have d := size _ (List.mem_append_left _ hd)
  have gate := size _ (List.mem_append_right _ hr)
  have hn : 0<u.n := by unfold PortBill.physical at d;omega
  have valid : PortGauge.Valid u.n s₀ (first w k r) (second w k r) :=
    ⟨d,gate,by rw [←pre _ hd _ hr];exact nz⟩
  obtain ⟨y,s₁,j,run,event,out⟩ := PortGauge.run a sc live inp valid
  have spec := FiveStoreBudget.tick_spec event
  refine ⟨y,s₁,j,run.mono (pay a hn hc deg j),out,event,after v p pre event,?_,
    spec.2.2 (FiveBound.width_pos hn)⟩
  simpa only [PortGauge.edit,FiveStoreBudget.credit,FiveStoreBudget.force,Nat.zero_mul,Nat.add_zero] using spec.2.1

#print axioms pay
#print axioms paid
end Device
end Gauge
end Reopen
end Exit
end PortChart

