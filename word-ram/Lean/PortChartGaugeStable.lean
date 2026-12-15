import PortChartGaugePrice

/-! An exterior elimination cannot change any cut's tip-to-outside coefficients, not just those of its own gate. This locks BT1/BT2 for siblings and ancestors, and is stronger than preserving nonzero pivots. -/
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

variable (v : Vault sc u g w) (p : Pivot g w k r) (off : w.sets k y=false)
include v p

include off

theorem ancestor (m : l∈w.cs) (eq : y=tip w l) (hit : Touch g.M y r)
    (adj : Touch g.M (tip w k) x) : w.sets l x=true := by
  subst y
  have ne : k≠l := by
    intro e
    subst l
    exact Bool.false_ne_true (off.symm.trans (exclusive v p.key).2)
  have inL : w.sets l r=true := by
    rcases arrive v m hit with h|h
    · exact h
    exact False.elim (Bool.false_ne_true
      (off.symm.trans ((shared v m p.key (Ne.symm ne)).symm.trans (h ▸ p.inside))))
  have sub : Below w.sets k l := by
    rcases v.top.lam k p.key l m with s|s|apart
    · exact s
    · exact False.elim (Bool.false_ne_true (off.symm.trans (s _ (exclusive v m).2)))
    exact False.elim (Bool.false_ne_true ((apart _ p.inside).symm.trans inL))
  exact inside v p.key m ne sub (cabin_iff.mpr (arrive v p.key adj))

theorem tipFixed (m : l∈w.cs) (out : w.sets l x=false) :
    (step g w k r y).M (tip w l) x=g.M (tip w l) x ∧
    (step g w k r y).M x (tip w l)=g.M x (tip w l) := by
  constructor
  · apply Classical.byContradiction
    intro chg
    rcases changed chg with ⟨eq,d,h⟩|⟨_,d,_⟩
    · exact Bool.false_ne_true (out.symm.trans
        (ancestor v p off m eq.symm (.inl h) (.inl d)))
    exact noTip v m p.key (.inl d)
  apply Classical.byContradiction
  intro chg
  rcases changed chg with ⟨_,d,_⟩|⟨eq,d,h⟩
  · exact noTip v p.key m (.inl d)
  exact Bool.false_ne_true (out.symm.trans
    (ancestor v p off m eq.symm (.inr h) (.inr d)))

theorem secure (m : l∈w.cs) :
    (step g w k r y).M (w.link l).1 (w.link l).2 ≠ 0 ∧
    (if w.sets l (w.link l).1 then
      ∀ j,w.sets l j=false → (step g w k r y).M (w.link l).1 j≠0 → j=(w.link l).2
    else
      ∀ i,w.sets l i=false → (step g w k r y).M i (w.link l).2≠0 → i=(w.link l).1) := by
  have f := tipFixed v p off m (exclusive v m).1
  obtain ⟨nz,gated⟩ := v.secure l m
  split
  next row =>
    rw [tip,bud,ite_eq_left row,ite_eq_left row] at f
    rw [ite_eq_left row] at gated
    refine ⟨f.1.symm ▸ nz,?_⟩
    intro j out hit
    have z := (tipFixed v p off m out).1
    rw [tip,ite_eq_left row] at z
    exact gated _ out (z ▸ hit)
  next col =>
    rw [tip,bud,ite_eq_right col,ite_eq_right col] at f
    rw [ite_eq_right col] at gated
    refine ⟨f.2.symm ▸ nz,?_⟩
    intro i out hit
    have z := (tipFixed v p off m out).2
    rw [tip,ite_eq_right col] at z
    exact gated _ out (z ▸ hit)

theorem vault [Std.IsLinearOrder P] [OrderedAdd P] :
    Vault sc u (step g w k r y) w :=
  ⟨grounded v p off,v.layout,v.top,v.strict,fun _ m=>secure v p off m,
    v.ff,v.due,dual v p off,v.unique,v.own,v.real,v.scope⟩

omit v p off [DecidableEq F] [DecidableLE P] in
theorem residual (old : Residual sc u g w origin) :
    Residual sc u (step g w k r y) w origin := by
  intro e m one
  obtain ⟨outside,absent,zero,price⟩ := old _ m one
  refine ⟨outside,absent,?_,price⟩
  intro i
  by_cases eq : (step g w k r y).M i e.2=g.M i e.2
  · exact eq.trans (zero _)
  rcases changed eq with ⟨_,chg,_⟩|⟨same,_,chg⟩
  · exact False.elim (chg (zero _))
  exact False.elim (chg (same ▸ zero _))

#print axioms tipFixed
#print axioms secure
#print axioms vault
#print axioms residual
end Gauge
end Reopen
end Exit
end PortChart

