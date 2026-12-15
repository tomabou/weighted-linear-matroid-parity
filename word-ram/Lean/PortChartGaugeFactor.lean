import PortChartGaugeRun

/-! The actual changed chart is its predecessor plus one outer product, not one rank correction per target. The proof is orientation independent and holds at all cells, including the padded zeros. -/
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

def row (w : Books P) (k : Nat) := w.sets k (w.link k).1

def get (g : Tray F) (w : Books P) (k i j : Nat) :=
  if row w k then g.M i j else g.M j i

def factor (g : Tray F) (w : Books P) (k r i : Nat) :=
  if i∈support w k g.axes then -(get g w k i r/get g w k (tip w k) r) else 0

def left (g : Tray F) (w : Books P) (k r i : Nat) :=
  if row w k then factor g w k r i else get g w k (tip w k) i

def right (g : Tray F) (w : Books P) (k r j : Nat) :=
  if row w k then get g w k (tip w k) j else factor g w k r j

variable {xs : List Nat}
omit [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem one (g : Tray F) (w : Books P) (k r y i j : Nat) :
    get (step g w k r y) w k i j =
      if i=y then get g w k i j - get g w k y r / get g w k (tip w k) r *
        get g w k (tip w k) j else get g w k i j := by
  cases e : w.sets k (w.link k).1 <;>
    simp only [get,row,step,op,perform,e,Bool.false_eq_true,↓reduceIte,turn,ParityProjection.col]

omit [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem formula (nd : xs.Nodup) (off : tip w k∉xs) (g : Tray F) (r i j : Nat) :
    get (run g w k r xs) w k i j =
      if i∈xs then get g w k i j - get g w k i r/get g w k (tip w k) r *
        get g w k (tip w k) j else get g w k i j := by
  induction xs generalizing g with
  | nil => simp [run]
  | cons y ys ih =>
    obtain ⟨no,tail⟩ := List.nodup_cons.mp nd
    have ne : tip w k≠y := fun e=>off (List.mem_cons.mpr (.inl e))
    have ht : tip w k∉ys := fun m=>off (List.mem_cons_of_mem _ m)
    change get (run (step g w k r y) w k r ys) w k i j=_
    rw [ih tail ht]
    by_cases same : i=y
    · subst i
      rw [ite_eq_right no,ite_eq_left List.mem_cons_self,one,ite_eq_left rfl]
    simp only [one,ite_eq_right ne,List.mem_cons,same,false_or,↓reduceIte]

variable (v : Vault sc u g w) (m : k∈w.cs)
include v m

theorem chart (r i j : Nat) :
    get (clear g w k r) w k i j =
      if i∈support w k g.axes then get g w k i j - get g w k i r/get g w k (tip w k) r *
        get g w k (tip w k) j else get g w k i j := by
  refine formula (List.Nodup.sublist (List.filter_sublist) v.grounded.sparse.1) ?_ g r i j
  intro e
  have z := (List.mem_filter.mp e).2
  rw [(exclusive v m).2] at z
  contradiction

theorem increment (r i j : Nat) :
    get (clear g w k r) w k i j =
      get g w k i j + factor g w k r i * get g w k (tip w k) j := by
  rw [chart v m,factor]
  split <;> grind

theorem rankOne (r i j : Nat) :
    (clear g w k r).M i j = g.M i j + left g w k r i * right g w k r j := by
  cases e : row w k with
  | true =>
    have z := increment v m r i j
    simp only [get,left,right,e,↓reduceIte] at z ⊢
    exact z
  | false =>
    have z := increment v m r j i
    simp only [get,left,right,e,Bool.false_eq_true,↓reduceIte] at z ⊢
    rw [CommRing.mul_comm]
    exact z

#print axioms formula
#print axioms rankOne
end Gauge
end Reopen
end Exit
end PortChart

