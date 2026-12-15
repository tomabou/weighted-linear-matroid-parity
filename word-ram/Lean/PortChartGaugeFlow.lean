import PortChartGaugeCommon

/-! Both orientations of the gauge change are literal dummy-axis projections on the existing shelf. Every altered position exposes its two old nonzero factors. -/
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
theorem colSource {M : Nat→Nat→F} {e : ParityProjection.Op Nat}
    (chg : ParityProjection.col M e i j≠M i j) :
    j=e.y ∧ M i e.d≠0 ∧ M e.r e.y≠0 := by
  obtain ⟨same,nz⟩ := ParityGuard.donor _ _ chg
  refine ⟨same,nz,?_⟩
  intro miss
  apply chg
  rw [ParityProjection.col,ite_eq_left same,miss,Field.div_eq_mul_inv]
  grind

omit [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem changed (chg : (step g w k r y).M i j≠g.M i j) :
    (i=y ∧ g.M (tip w k) j≠0 ∧ g.M y r≠0) ∨
      (j=y ∧ g.M i (tip w k)≠0 ∧ g.M r y≠0) := by
  change perform g.M (op w k r y) i j≠g.M i j at chg
  rw [perform] at chg
  split at chg
  · exact .inl (colSource (M:=turn g.M) (i:=j) (j:=i) chg)
  exact .inr (colSource chg)

omit [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem sparse (h : g.Sparse) : (step g w k r y).Sparse := by
  refine ⟨h.1,?_⟩
  intro i j nz
  by_cases eq : (step g w k r y).M i j=g.M i j
  · exact h.2 i j (eq ▸ nz)
  rcases changed eq with ⟨rfl,l,q⟩|⟨rfl,l,q⟩
  · exact ⟨(h.2 _ _ q).1,(h.2 _ _ l).2⟩
  exact ⟨(h.2 _ _ l).1,(h.2 _ _ q).2⟩

variable (v : Vault sc u g w) (p : Pivot g w k r) (off : w.sets k y=false)
include v p

include off in
theorem grounded :
    (step g w k r y).Grounded (normalized u) u.rows (ends (graph u)) := by
  let gnd := v.grounded
  refine ⟨gnd.part,gnd.real,?_,sparse gnd.sparse⟩
  have nd := (List.nodup_append.mp (List.nodup_append.mp gnd.sparse.1).2.1).2.1
  refine ParityInsertFlow.project gnd.table nd (op w k r y) ⟨?_,?_⟩
  · change y≠tip w k
    intro e
    exact Bool.false_ne_true (off.symm.trans (e ▸ (exclusive v p.key).2))
  obtain ⟨row,col⟩ := endsOf v p.key
  simp only [op,tip]
  split <;> assumption

theorem erased (y : Nat) : ¬Touch (step g w k r y).M y r := by
  have next : (step g w k r y).Sparse := sparse v.grounded.sparse
  obtain ⟨row,col⟩ := endsOf v p.key
  have hit := p.hit
  by_cases dir : w.sets k (w.link k).1=true
  · have line : tip w k∈g.rows := by rw [tip,ite_eq_left dir];exact List.mem_append_right _ row
    have nz := hit.resolve_right (fun bad=>Shelf.noCross v.grounded.sparse line
      (v.grounded.sparse.2 _ _ bad).2)
    have zero : (step g w k r y).M y r=0 := by
      change perform g.M (op w k r y) y r=0
      rw [perform,ite_eq_left (show (op w k r y).row=true from dir)]
      exact clears (turn g.M) (op w k r y) nz
    intro bad
    exact Shelf.noCross next (next.2 _ _ (bad.resolve_left (fun h=>h zero))).1
      (v.grounded.sparse.2 _ _ nz).2
  have line : tip w k∈g.cols := by rw [tip,ite_eq_right dir];exact List.mem_append_right _ col
  have nz := hit.resolve_left (fun bad=>Shelf.noCross v.grounded.sparse
    (v.grounded.sparse.2 _ _ bad).1 line)
  have zero : (step g w k r y).M r y=0 := by
    change perform g.M (op w k r y) r y=0
    rw [perform,ite_eq_right (show ¬(op w k r y).row=true from dir)]
    exact clears g.M (op w k r y) nz
  intro bad
  exact Shelf.noCross next (v.grounded.sparse.2 _ _ nz).1
    (next.2 _ _ (bad.resolve_right (fun h=>h zero))).2

#print axioms changed
#print axioms grounded
#print axioms erased
end Gauge
end Reopen
end Exit
end PortChart

