import PortChartGaugeMatch

/-! One rank bill covers both the entire first-contact search and the guarded edit itself. The only rebuild credit is the one measured by the compiled Store transition. -/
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
open PortGauge.Seek (Ready)
variable {l n j c₀ : Nat} {x₀ : Ctrl F P}

def required (a : Recipe .rect (2*l) (4*l+1)) :=
  PortClipCharge.minimum a+StencilPivotBuild.price a.tab

theorem seekFee (a : Recipe .rect (2*l) (4*l+1)) (hn : 0<n) (hnl : i≤PortBill.physical n) :
    PortGauge.Seek.fee a.tab (width n) i ≤
      (StencilPivotBuild.price a.tab+5)*(PortBill.physical n*width n)+1 := by
  have hw := FiveBound.width_pos hn
  have bound := StencilPivotBuild.chargedRead a.tab hw
  have q : PortGauge.Seek.charge a.tab (width n)+20≤(StencilPivotBuild.price a.tab+5)*width n := by
    unfold PortGauge.Seek.charge StencilPivotBuild.firstFee
    rw [Nat.add_mul]
    omega
  unfold PortGauge.Seek.fee
  rw [Nat.mul_left_comm (StencilPivotBuild.price a.tab+5)]
  exact Nat.add_le_add_right (Nat.mul_le_mul hnl q) 1

theorem fullFee (a : Recipe .rect (2*l) (4*l+1)) (hn : 0<n) (hnl : i≤PortBill.physical n)
    (hc : required a≤c₀) (deg j : Nat) :
    PortGauge.Seek.fee a.tab (width n) i+(PortGauge.amount a n j+2)+1 ≤ tariff a n c₀ deg j := by
  have high := PortRankLedger.cost_part (o:=FiveStore.Op.rank (fun _=>(0 : Nat)) (fun _=>0))
    (bill:=bill j) (j:=j) ⟨rfl,rfl⟩ n (StencilRepeat.fee a (PortBill.physical n)) c₀ deg
  rw [show FiveStoreBudget.credit (FiveStore.Op.rank (fun _=>(0 : Nat)) (fun _=>0))=1 from rfl,Nat.one_mul,
    Nat.mul_add j,Nat.mul_add c₀,Nat.mul_add c₀] at high
  have h1 : 1≤c₀ := by unfold required PortClipCharge.minimum at hc;omega
  have h2 : 256≤c₀ := by unfold required PortClipCharge.minimum at hc;omega
  have hw := FiveBound.width_pos hn
  have pos : 0<PortBill.physical n*width n := Nat.mul_pos (Nat.mul_pos (by decide : 0<64) hn) hw
  have p := Nat.mul_le_mul_right (PortBill.physical n*width n) hc
  have q := Nat.mul_le_mul_right (j*StencilRepeat.fee a (PortBill.physical n)) h1
  have z := Nat.mul_le_mul_right (j*(PortBill.physical n)^2) h2
  have left := seekFee a hn hnl
  rw [required,PortClipCharge.minimum,Nat.add_mul,Nat.add_mul,Nat.add_mul] at p
  rw [Nat.add_mul] at left
  rw [Nat.one_mul] at q
  apply Nat.le_trans _ high
  rw [PortGauge.amount,StencilEdit.fee,Nat.mul_add j,Nat.mul_left_comm j 256]
  unfold StencilClipBuild.factor at p
  unfold StencilGaugeBuild.factor
  omega

variable (v : Vault sc u g w)
include v

theorem slotsBound (size : ∀i∈g.axes,i<PortBill.physical u.n) :
    (opposite g w k).length≤PortBill.physical u.n := by
  have nd : (opposite g w k).Nodup := by
    unfold opposite
    split
    · exact (List.nodup_append.mp v.grounded.sparse.1).2.1
    exact (List.nodup_append.mp v.grounded.sparse.1).1
  have sub : opposite g w k⊆List.range (PortBill.physical u.n) :=
    fun _ h=>List.mem_range.mpr (size _ (oppositeAxis h))
  by_cases h : (opposite g w k).length≤PortBill.physical u.n
  · exact h
  have e := (ParityAcyclic.full nd sub (by rw [List.length_range];omega)).length_eq
  rw [List.length_range] at e
  omega

#print axioms slotsBound
#print axioms fullFee
end Device
end Gauge
end Reopen
end Exit
end PortChart

