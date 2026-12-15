import PortChartGaugeReentry
import BoardDouble

/-! Every same-slot elimination leaves the entire bud-to-interior panel fixed, provided the two directed gate protections held before the edit. -/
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

variable (v : Vault sc u g w) (safe : Double g w) (p : Pivot g w k r)
    (m : l∈w.cs) (inner : w.sets l i=true)
include v p m inner

theorem away (ex : w.sets k i=false) (hit : Touch g.M (tip w k) (bud w l)) : False := by
  have live := cabin_iff.mpr (arrive v p.key hit)
  have bud₀ : cabin w l (bud w l)=true := cabin_iff.mpr (.inr rfl)
  rcases comparable v p.key m live bud₀ with sub|sub
  · have ne : k≠l := fun e=>Bool.false_ne_true (ex.symm.trans (e.symm ▸ inner))
    exact Bool.false_ne_true ((exclusive v m).1.symm.trans (Reopen.inside v p.key m ne sub live))
  exact Bool.false_ne_true (ex.symm.trans (sub _ inner))

include safe

theorem still (off : w.sets k (bud w l)=false) (hit : Touch g.M (tip w k) i)
    (port : Touch g.M (bud w l) r) : False := by
  have live := cabin_iff.mpr (arrive v p.key hit)
  rcases comparable v p.key m live (cabin_iff.mpr (.inl inner)) with sub|sub
  · have eq : r=tip w l := safe _ m _ (sub _ p.inside) port
    exact noTip v p.key m (eq ▸ p.hit)
  have ne : l≠k := by
    intro e
    subst l
    have eq : r=tip w k := safe _ m _ p.inside port
    exact noTip v p.key m (eq ▸ p.hit)
  exact Bool.false_ne_true (off.symm.trans
    (Reopen.inside v m p.key ne sub (cabin_iff.mpr (.inr rfl))))

theorem panel (off : w.sets k y=false) :
    (step g w k r y).M (bud w l) i=g.M (bud w l) i ∧
    (step g w k r y).M i (bud w l)=g.M i (bud w l) := by
  constructor
  · apply Classical.byContradiction
    intro e
    rcases changed e with ⟨eq,a,b⟩|⟨eq,a,_⟩
    · subst y
      exact still v safe p m inner off (.inl a) (.inl b)
    subst y
    exact away v p m inner off (.inr a)
  apply Classical.byContradiction
  intro e
  rcases changed e with ⟨eq,a,_⟩|⟨eq,a,b⟩
  · subst y
    exact away v p m inner off (.inl a)
  subst y
  exact still v safe p m inner off (.inr a) (.inr b)

omit m inner

theorem once (off : w.sets k y=false) :
    Double (step g w k r y) w := by
  intro l ml i on hit
  obtain ⟨a,b⟩ := panel v safe p ml on off
  change (step g w k r y).M (bud w l) i≠0 ∨ (step g w k r y).M i (bud w l)≠0 at hit
  rw [a,b] at hit
  exact safe _ ml _ on hit

variable [Std.IsLinearOrder P] [OrderedAdd P]

theorem many (outside : ∀y∈xs,w.sets k y=false) : Double (run g w k r xs) w := by
  induction xs generalizing g with
  | nil => exact safe
  | cons y ys ih =>
    have e := outside _ List.mem_cons_self
    have q := p.persists (restrict v p e) (exclusive v p.key).2
    exact ih (vault v p e) (once v safe p e) q (fun _ h=>outside _ (List.mem_cons_of_mem _ h))

theorem cleared : Double (clear g w k r) w := by
  refine many v safe p ?_
  intro y h
  simpa only [Bool.not_eq_true'] using (List.mem_filter.mp h).2

omit p
variable [DecidableEq P]

theorem routine (f : Pick F) (xs : List Nat) : Double (traverse w f g xs) w := by
  induction xs generalizing g with
  | nil => exact safe
  | cons k ks ih =>
    change Double (traverse w f (visit w f g k) ks) w
    rw [visit]
    cases f g k with
    | none => exact ih v safe
    | some r =>
      dsimp only
      by_cases a : accepts g w k r=true
      · rw [ite_eq_left a]
        have q := test.mp a
        exact ih (done v q).2.1.vault (cleared v safe q)
      rw [ite_eq_right a]
      exact ih v safe

#print axioms panel
#print axioms cleared
#print axioms routine
end Shielded
end Gauge
end Reopen
end Exit
end PortChart

