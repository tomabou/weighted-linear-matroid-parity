import PortChartGaugeSettled

/-! Inner coefficient tables of finalized keys stay literal, not merely row-equivalent. This lets intranormal path certificates depend on every field value, while external-port support is only required to shrink. -/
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

structure Kept (g a : Tray F) (w : Books P) (l : Nat) : Prop extends Layout g a where
  inside : ∀ i j,w.sets l i=true→w.sets l j=true→a.M i j=g.M i j
  cover : ∀ i,w.sets l i=true→exposed a w l i→exposed g w l i

variable {a₁ a₂ : Tray F} {xs : List Nat}

omit [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem Kept.refl (g : Tray F) (w : Books P) (l : Nat) : Kept g g w l :=
  ⟨⟨rfl,rfl,rfl,rfl⟩,fun _ _ _ _=>rfl,fun _ _ h=>h⟩

omit [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem Kept.trans (f : Kept g a₁ w l) (h : Kept a₁ a₂ w l) : Kept g a₂ w l :=
  ⟨f.toLayout.trans h.toLayout,
    fun i j x y=>(h.inside i j x y).trans (f.inside i j x y),
    fun i m p=>f.cover i m (h.cover i m p)⟩

omit [DecidableEq F] [DecidableLE P] in
theorem Kept.settled (f : Kept g a₁ w l)
    (h : Settled sc u g w routes l) : Settled sc u a₁ w routes l :=
  ⟨f.realB.symm ▸ h.1,fun i m e=>h.2 i m (f.cover i m e)⟩

variable (v : Vault sc u g w) (p : Pivot g w k r) (off : w.sets k y=false)
    (m : l∈w.cs) (later : ¬Below w.sets k l)
include v p m later

include off in
theorem divided (on : w.sets l y=true) (adj : Touch g.M (tip w k) x) :
    w.sets l x=false := by
  have apart : ∀ i,w.sets k i=true → w.sets l i=false := by
    rcases v.top.lam k p.key l m with s|s|aside
    · exact False.elim (later s)
    · exact False.elim (Bool.false_ne_true (off.symm.trans (s _ on)))
    exact aside
  have ne : k≠l := fun e=>later (by rw [e];exact fun _ h=>h)
  rcases arrive v p.key adj with h|rfl
  · exact apart x h
  exact (shared v p.key m ne).trans (apart _ (exclusive v p.key).2)

include off in
theorem stepKeeps : Kept g (step g w k r y) w l := by
  refine ⟨⟨rfl,rfl,rfl,rfl⟩,?_,fun _ h=>incidence v p off m later h⟩
  intro i j hi hj
  apply Classical.byContradiction
  intro changedCell
  rcases changed changedCell with ⟨rfl,nz,_⟩|⟨rfl,nz,_⟩
  · exact Bool.false_ne_true ((divided v p off m later hi (.inl nz)).symm.trans hj)
  exact Bool.false_ne_true ((divided v p off m later hj (.inr nz)).symm.trans hi)

variable [Std.IsLinearOrder P] [OrderedAdd P]

theorem passKeeps (outside : ∀ y∈xs,w.sets k y=false) :
    Kept g (run g w k r xs) w l := by
  induction xs generalizing g with
  | nil => exact Kept.refl _ _ _
  | cons y ys ih =>
    have e := outside _ List.mem_cons_self
    have z := p.persists (restrict v p e) (exclusive v p.key).2
    exact (stepKeeps v p e m later).trans
      (ih (vault v p e) z (fun _ h=>outside _ (List.mem_cons_of_mem _ h)))

theorem keeps : Kept g (clear g w k r) w l := by
  refine passKeeps v p m later ?_
  intro y h
  simpa only [Bool.not_eq_true'] using (List.mem_filter.mp h).2

#print axioms keeps
#print axioms Kept.settled
end Gauge
end Reopen
end Exit
end PortChart

