import PortChartGaugeController
import PortChartGaugeAbsorb

/-! Only actual row-column entries are identified with the ambient Store. The orientation and Boolean polarity change together; a transposed packet moves the reciprocal to the other factor. -/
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

def rotate (w : Books P) (k : Nat) := !(row w k)
def first (w : Books P) (k r : Nat) := if row w k then tip w k else r
def second (w : Books P) (k r : Nat) := if row w k then r else tip w k

def packet (A : Nat→Nat→F) (w : Books P) (k r : Nat) :=
  PortGauge.edit A (w.sets k) (rotate w k) (first w k r) (second w k r)

variable (v : Vault sc u g w) (p : Pivot g w k r)
include v p

theorem slots : first w k r∈g.rows ∧ second w k r∈g.cols ∧
    g.M (first w k r) (second w k r)≠0 := by
  have nz := pivotNonzero v p
  cases e : row w k <;>
    simp only [first,second,get,e,Bool.false_eq_true,↓reduceIte] at nz ⊢ <;>
    exact ⟨(v.grounded.sparse.2 _ _ nz).1,(v.grounded.sparse.2 _ _ nz).2,nz⟩

theorem agree (pre : agrees g.M A g.rows g.cols) :
    agrees (clear g w k r).M (dense A (packet A w k r)) g.rows g.cols := by
  intro i hi j hj
  obtain ⟨hd,hr,_⟩ := slots v p
  have base := pre i hi j hj
  have a := pre i hi _ hr
  have b := pre _ hd j hj
  have c := pre _ hd _ hr
  have mi : i∈g.axes := List.mem_append_left _ hi
  have mj : j∈g.axes := List.mem_append_right _ hj
  rw [rankOne v p.key]
  cases e : row w k <;>
    simp only [first,second,rotate,left,right,factor,get,packet,dense,PortGauge.edit,
      StencilGaugePair.left,StencilGaugePair.right,StencilGaugeLane.flags,
      StencilClipGate.mask,StencilPivotScalar.raw,support,List.mem_filter,
      mi,mj,e,Bool.not_false,Bool.not_true,Bool.false_eq_true,Bool.true_eq_false,
      ↓reduceIte,Field.div_eq_mul_inv] at a b c ⊢ <;>
    grind

theorem after (pre : agrees g.M (eval s₀) g.rows g.cols) {b j : Nat}
    (event : FiveStoreBudget.tick b s₀ (packet (eval s₀) w k r)=some (s₁,j)) :
    agrees (clear g w k r).M (eval s₁) (clear g w k r).rows (clear g w k r).cols := by
  have lay := runLayout g w k r (support w k g.axes)
  change Layout g (clear g w k r) at lay
  rw [(FiveStoreBudget.tick_spec event).1, Shelf.rows,Shelf.cols,lay.realB,lay.realN,
    lay.spareD,lay.spareE]
  exact agree v p pre

#print axioms slots
#print axioms agree
#print axioms after
end Device
end Gauge
end Reopen
end Exit
end PortChart

