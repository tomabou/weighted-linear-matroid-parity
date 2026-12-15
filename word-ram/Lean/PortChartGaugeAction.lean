import PortChartGaugePrepare

/-! Every rebuilt array begins with volatile low registers. The charged step includes cursor refresh and mask formation, as well as the two WHILE searches and actual rank dispatch. -/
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

open PortGauge.Deck (Gap Card Anchor Saved Guard Still key prepare steer prepFee steerFee)
open Heritage (selector)
variable {h : Harvest F P} {todo ks : List Nat} {y₀ z₀ : Ctrl F P}
    {M A₀ J E : Nat} {g₁ g₂ : Tray F}

def body (a : Recipe .rect (2*l) (4*l+1)) :=
  (prepare ;;ₚ program a) ;;ₚ steer a.tab

def whileCmd (a : Recipe .rect (2*l) (4*l+1)) := loop (.le 42 41) (body a)
def full (a : Recipe .rect (2*l) (4*l+1)) := steer a.tab ;;ₚ whileCmd a

def charge (a : Recipe .rect (2*l) (4*l+1)) (n c deg len j : Nat) :=
  PortBill.cost ⟨0,len,j,0⟩ (PortFuel.prices n c deg (StencilRepeat.fee a (PortBill.physical n)))

def quota (a : Recipe .rect (2*l) (4*l+1)) := required a + 64

theorem rate (a : Recipe .rect (2*l) (4*l+1)) (n c deg len j : Nat) :
    charge a n c deg len j=PortAdaptive.factor c deg n *
      (len*(PortBill.physical n*width n)+j*((PortBill.physical n)^2+StencilRepeat.fee a (PortBill.physical n))) := by
  rw [charge,PortFuel.scale]
  simp [PortBill.cost,PortBill.rent,PhaseMachine.Bill.price,Nat.mul_comm]

theorem next (a : Recipe .rect (2*l) (4*l+1)) (hn : 0<n)
    (hc : quota a≤c₀) (deg j : Nat) :
    prepFee (PortBill.physical n) + tariff a n (required a) deg j+
      steerFee (PortBill.physical n) + 2 ≤ charge a n c₀ deg 1 j := by
  change _ + charge a n (required a) deg 1 j+_+2 ≤ _
  rw [rate,rate,Nat.one_mul]
  let t := PortBill.physical n*width n+j*((PortBill.physical n)^2+StencilRepeat.fee a (PortBill.physical n))
  have pos : 0<PortBill.physical n := Nat.mul_pos (by decide : 0<64) hn
  have room : PortBill.physical n ≤ t := Nat.le_trans
    (Nat.le_mul_of_pos_right _ (FiveBound.width_pos hn)) (Nat.le_add_right _ _)
  have a1 := Nat.mul_le_mul_right ((n.log2+1)^deg) hc
  rw [quota,Nat.add_mul] at a1
  have p : 64≤64*(n.log2+1)^deg := Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))
  have m : PortAdaptive.factor (required a) deg n+64≤PortAdaptive.factor c₀ deg n := by
    unfold PortAdaptive.factor;omega
  have q := Nat.mul_le_mul_right t m
  rw [Nat.add_mul] at q
  unfold prepFee steerFee
  unfold t at *
  omega

theorem tally (a : Recipe .rect (2*l) (4*l+1)) (n c deg len j k : Nat) :
    charge a n c deg (len+1) (j+k)=charge a n c deg 1 j+charge a n c deg len k := by
  rw [rate,rate,rate,Nat.add_mul,Nat.add_mul]
  simp only [Nat.mul_add]
  omega

def Cards (u : Input F P) (g : Tray F) (w : Books P) (M A : Nat) (x : Ctrl F P) :
    Nat→List Nat→Prop
  | _,[] => True
  | J,k::ks => Card (PortBill.physical u.n) M A x (query w k) (opposite g w k) J ∧
       Cards u g w M A x (J+7) ks

omit [Field F] [DecidableEq F] [LE P] [DecidableLE P] in
theorem Cards.move (c : Cards u g w M A₀ x₀ J ks) (lay : Layout g g₁)
    (a : Still (M+PortBill.physical u.n) A₀ x₀ y₀) : Cards u g₁ w M A₀ y₀ J ks := by
  induction ks generalizing J with
  | nil => trivial
  | cons k ks ih =>
    have same : opposite g₁ w k=opposite g w k := by
      simp only [opposite,Shelf.rows,Shelf.cols,lay.realB,lay.realN,lay.spareD,lay.spareE]
    exact ⟨same.symm ▸ c.1.keep a,ih c.2⟩

structure Scene (t : TensorBlocks.Table) (u : Input F P) (g : Tray F) (w : Books P)
    (M A : Nat) (x : Ctrl F P) (s : Store F) (J : Nat) (ks : List Nat) : Prop where
  gap : Gap t u M A x
  live : Live t u s x
  size : ∀i∈g.axes,i<PortBill.physical u.n
  matrix : agrees g.M (eval s) g.rows g.cols
  cards : Cards u g w M A x J ks
  saved : Saved t u x J (J+7*ks.length)

#print axioms next
#print axioms tally
#print axioms Cards.move
end Device
end Gauge
end Reopen
end Exit
end PortChart

