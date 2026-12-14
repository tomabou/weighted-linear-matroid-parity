import PortChartGaugeFlow

/-! A key's tip lies metrically between every interior pivot and every exterior label, even when the key is nested. This yields the exact price inequality for a cross-boundary elimination in the opposite direction from the usual bud shear. -/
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

theorem median (m : l∈w.cs) :
    w.sets l (tip w k)=w.sets l y ∨ w.sets l (tip w k)=w.sets l r := by
  have own := exclusive v p.key
  by_cases ne : k=l
  · subst l; exact .inr (own.2.trans p.inside.symm)
  rcases v.top.lam k p.key l m with sub|sub|apart
  · exact .inr ((sub _ own.2).trans (sub _ p.inside).symm)
  · have a : w.sets l y=false := Bool.eq_false_iff.mpr
      (fun h=>Bool.false_ne_true (off.symm.trans (sub _ h)))
    have b : w.sets l (bud w k)=false := Bool.eq_false_iff.mpr
      (fun h=>Bool.false_ne_true (own.1.symm.trans (sub _ h)))
    exact .inl ((shared v p.key m ne).symm.trans (b.trans a.symm))
  exact .inr ((apart _ own.2).trans (apart _ p.inside).symm)

theorem additive :
    sep w.sets w.q w.cs y r=sep w.sets w.q w.cs y (tip w k)+
      sep w.sets w.q w.cs (tip w k) r := by
  suffices aux : ∀ xs, xs⊆w.cs → sep w.sets w.q xs y r=sep w.sets w.q xs y (tip w k)+
      sep w.sets w.q xs (tip w k) r from aux _ (fun _ e=>e)
  intro xs
  induction xs with
  | nil => intro;simp only [sep];grind
  | cons l ls ih =>
    intro sub
    have m := median v p off (sub List.mem_cons_self)
    rw [sep,sep,sep,ih (fun _ e=>sub (List.mem_cons_of_mem _ e))]
    rcases m with e|e <;> rw [e] <;> simp only [↓reduceIte] <;> grind

variable [Std.IsLinearOrder P] [OrderedAdd P]

theorem paid (hit : Touch g.M y r) :
    sep w.sets w.q w.cs y (tip w k) ≤ w.p y-w.p (tip w k) := by
  have b : sep w.sets w.q w.cs y r ≤ w.p y+w.p r := by
    rcases hit with left|right
    · exact v.dual y r left
    rw [sep_symm,AddCommMonoid.add_comm]
    exact v.dual _ _ right
  rw [additive v p off,p.tight] at b
  grind only

theorem funded (hit : Touch g.M y r) (adj : Touch g.M (tip w k) x) :
    sep w.sets w.q w.cs y x ≤ w.p y+w.p x := by
  have b : sep w.sets w.q w.cs (tip w k) x ≤ w.p (tip w k)+w.p x := by
    rcases adj with left|right
    · exact v.dual _ _ left
    rw [sep_symm,AddCommMonoid.add_comm]
    exact v.dual _ _ right
  have a := paid v p off hit
  have z := triangle (S:=w.sets) (q:=w.q) (cs:=w.cs)
    (fun l m=>(v.strict l m).1) y (tip w k) x
  grind only

theorem dual : ForestLine.CutShear.Feasible w.sets w.q w.cs w.p (step g w k r y).M := by
  intro i j nz
  by_cases e : (step g w k r y).M i j=g.M i j
  · exact v.dual _ _ (e ▸ nz)
  rcases changed e with ⟨rfl,a,b⟩|⟨rfl,a,b⟩
  · exact funded v p off (.inl b) (.inl a)
  rw [sep_symm,AddCommMonoid.add_comm]
  exact funded v p off (.inr b) (.inr a)

#print axioms median
#print axioms paid
#print axioms dual
end Gauge
end Reopen
end Exit
end PortChart

