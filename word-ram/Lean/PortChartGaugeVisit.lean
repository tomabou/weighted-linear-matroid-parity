import PortChartGaugeKeep

/-! A bounded, total bottom-up scheduler. A proposed pivot is checked on the current matrix and prices; a missing or invalid proposal is a no-op. Safety and rank accounting do not assume the selector is correct. -/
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

abbrev Pick (F : Type) := Tray F → Nat → Option Nat

variable [DecidableEq P]

def accepts (g : Tray F) (w : Books P) (k r : Nat) :=
  decide (k∈w.cs) && w.sets k r &&
  decide (g.M (tip w k) r≠0 ∨ g.M r (tip w k)≠0) &&
  decide (sep w.sets w.q w.cs (tip w k) r=w.p (tip w k)+w.p r)

def visit (w : Books P) (pick : Pick F) (g : Tray F) (k : Nat) : Tray F :=
  match pick g k with
  | none => g
  | some r => if accepts g w k r then clear g w k r else g

def traverse (w : Books P) (pick : Pick F) (g : Tray F) (ks : List Nat) :=
  ks.foldl (visit w pick) g

def sweep (w : Books P) (pick : Pick F) (g : Tray F) :=
  traverse w pick g w.cs.reverse

omit [LE P] [DecidableLE P] in
theorem test : accepts g w k r=true ↔ Pivot g w k r := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun ⟨⟨⟨m,s⟩,a⟩,p⟩=>⟨m,s,a,p⟩,fun p=>⟨⟨⟨p.key,p.inside⟩,p.hit⟩,p.tight⟩⟩

abbrev Update (F : Type) := (Nat→F) × (Nat→F)

def widthOne (g a : Tray F) :=
  ∃ e : Update F, ∀ i j,a.M i j = g.M i j + e.1 i * e.2 j

structure Visit (sc : Scalars P) (u : Input F P) (w : Books P)
    (g a : Tray F) (k : Nat) : Prop extends Layout g a where
  vault : Vault sc u a w
  seed : ∀ z, Residual sc u g w z → Residual sc u a w z
  kept : ∀ l∈w.cs, ¬Below w.sets k l → Kept g a w l
  rank : widthOne g a
  cost : (support w k g.axes).length ≤ g.axes.length

variable (v : Vault sc u g w)
include v

omit [DecidableEq P] in
theorem stay (k : Nat) : Visit sc u w g g k :=
  ⟨⟨rfl,rfl,rfl,rfl⟩,v,fun _ h=>h,fun l _ _=>Kept.refl g w l,
    ⟨⟨fun _=>0,fun _=>0⟩,fun _ _=>by dsimp only; grind⟩,List.length_filter_le _ _⟩

variable [Std.IsLinearOrder P] [OrderedAdd P]

omit [DecidableEq P] in
theorem act (p : Pivot g w k r) : Visit sc u w g (clear g w k r) k := by
  obtain ⟨layout,e,_,n⟩ := done v p
  exact ⟨layout,e.vault,e.seed,fun _ m x=>keeps v p m x,
    ⟨⟨left g w k r,right g w k r⟩,rankOne v p.key r⟩,n⟩

theorem advance (pick : Pick F) (k : Nat) : Visit sc u w g (visit w pick g k) k := by
  unfold visit
  cases pick g k with
  | none => exact stay v k
  | some r =>
    by_cases yes : accepts g w k r=true
    · simp only [ite_eq_left yes]
      exact act v (test.mp yes)
    simp only [ite_eq_right yes]
    exact stay v k

#print axioms test
#print axioms advance
end Gauge
end Reopen
end Exit
end PortChart

