import PortChartGaugeOrder

/-! Same-key re-projections coalesce to their last valid donor. The rank-one edit stream contains at most half the number of active axes; its exterior vector lengths sum to at most one half of their square. -/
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

omit [DecidableEq F] in
theorem absorbTerm (a b c d z : F) (nz : z≠0) :
    a-b*d-((c-b*z)/z)*d=a-(c/z)*d := by
  have h := Field.mul_inv_cancel nz
  simp only [Field.div_eq_mul_inv]
  grind

variable (v : Vault sc u g w)
include v

theorem pivotNonzero (p : Pivot g w k r) : get g w k (tip w k) r≠0 := by
  obtain ⟨a,b⟩ := endsOf v p.key
  by_cases e : w.sets k (w.link k).1=true
  · have line : tip w k∈g.rows := by rw [tip,ite_eq_left e];exact List.mem_append_right _ a
    rw [get,row,ite_eq_left e]
    exact p.hit.resolve_right (fun bad=>Shelf.noCross v.grounded.sparse line
      (v.grounded.sparse.2 _ _ bad).2)
  have line : tip w k∈g.cols := by rw [tip,ite_eq_right e];exact List.mem_append_right _ b
  rw [get,row,ite_eq_right e]
  exact p.hit.resolve_left (fun bad=>Shelf.noCross v.grounded.sparse
    (v.grounded.sparse.2 _ _ bad).1 line)

theorem size : 2*w.cs.length ≤ g.axes.length := by
  have hd : g.D.length=w.cs.length := by rw [v.layout.1,dr,Books.ds,List.length_map,List.length_map]
  have he : g.E.length=w.cs.length := by rw [v.layout.2,dc,Books.ds,List.length_map,List.length_map]
  simp only [Shelf.axes,Shelf.rows,Shelf.cols,List.length_append,hd,he]
  omega

variable [Std.IsLinearOrder P] [OrderedAdd P]

theorem absorbGet (p : Pivot g w k r) (q : Pivot g w k t) (i j : Nat) :
    get (clear (clear g w k r) w k t) w k i j=get (clear g w k t) w k i j := by
  obtain ⟨layout,b,_⟩ := done v p
  have off : tip w k∉support w k g.axes := by
    intro e
    have z := (List.mem_filter.mp e).2
    rw [(exclusive v p.key).2] at z
    contradiction
  rw [chart b.vault p.key t,layout.axes,chart v q.key t]
  simp only [chart v p.key r,ite_eq_right off]
  split
  · exact absorbTerm _ _ _ _ _ (pivotNonzero v q)
  rfl

theorem absorb (p : Pivot g w k r) (q : Pivot g w k t) :
    (clear (clear g w k r) w k t).M=(clear g w k t).M := by
  funext i j
  cases e : row w k with
  | true => simpa only [get,e,↓reduceIte] using absorbGet v p q i j
  | false => simpa only [get,e,Bool.false_eq_true,↓reduceIte] using absorbGet v p q j i

variable [DecidableEq P]

theorem sharp (pick : Pick F) :
    2*(stream w pick g w.cs.reverse).length≤g.axes.length ∧
    2*work w pick g w.cs.reverse≤g.axes.length*g.axes.length := by
  obtain ⟨_,count,work⟩ := bounded v pick
  rw [count]
  exact ⟨size v,Nat.le_trans (Nat.mul_le_mul_left _ work)
    (by rw [← Nat.mul_assoc];exact Nat.mul_le_mul_right _ (size v))⟩

#print axioms absorb
#print axioms sharp
end Gauge
end Reopen
end Exit
end PortChart

