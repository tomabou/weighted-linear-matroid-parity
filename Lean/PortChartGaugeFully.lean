import PortChartGaugeDouble

/-! The complete installed gate, not just its secure half, supplies double-sided protection. Every later signed gauge retains it. -/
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

namespace Shielded
variable {xs : List Nat} {pick : Pick F}
variable [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P]
    [Std.LawfulOrderLT P] {h : Harvest F P} (ok : h.Sound sc u s w)

include ok

theorem installed : Double (rack h.board) (reserve h.board) := by
  let b := h.board
  let q := ok.annotation
  have v : Vault sc u (rack b) (reserve b) := ok.vault
  intro k mk i on hit
  have m : k∈b.cs := q.rosterOrder.subset mk
  obtain ⟨port,loc⟩ := q.indexed m
  obtain ⟨_,left,right⟩ := ok.capital.full _ port
  obtain ⟨rowD,colE⟩ := endsOf v mk
  have line : (b.active k).row∈(rack b).rows := List.mem_append_right _ rowD
  have column : (b.active k).col∈(rack b).cols := List.mem_append_right _ colE
  have live := v.scope k mk i on
  change mask b k i=true at on
  rw [maskAxis b k live] at on
  have mark := (loc.same i).mpr on
  change Touch (rack b).M (if mask b k (twin b k).1 then (twin b k).2 else (twin b k).1) i at hit
  change i=(if mask b k (twin b k).1 then (twin b k).1 else (twin b k).2)
  rw [maskAxis b k (q.twinIn m).1,twin,(ParityConnectGate.side loc).1] at hit ⊢
  split at hit
  next e =>
    rw [ite_eq_left e]
    have nz := hit.resolve_left (fun bad=>Shelf.noCross v.grounded.sparse
      (v.grounded.sparse.2 _ _ bad).1 column)
    exact Classical.byContradiction (fun d=>nz (right i (mark.trans e) d))
  next e =>
    rw [ite_eq_right e]
    have nz := hit.resolve_right (fun bad=>Shelf.noCross v.grounded.sparse
      line (v.grounded.sparse.2 _ _ bad).2)
    exact Classical.byContradiction (fun d=>nz (left i (mark.trans (Bool.eq_false_iff.mpr e)) d))

theorem restored (routes : Nat→List Nat) :
    Double (Heritage.post h routes) (reserve h.board) := by
  rw [Heritage.postEq]
  exact routine ok.vault (installed ok) (Heritage.selector h) (reserve h.board).cs.reverse

#print axioms installed
#print axioms restored
end Shielded
end Gauge
end Reopen
end Exit
end PortChart

