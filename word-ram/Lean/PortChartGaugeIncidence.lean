import PortChartGaugeStable

/-! A proper descendant or a disjoint sibling of the recut key cannot acquire a new exterior port. A route set valid there remains a cover even if every one of its old crossing entries disappears. -/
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

def exposed (g : Tray F) (w : Books P) (l i : Nat) : Prop :=
  ∃ j,cabin w l j=false ∧ Touch g.M i j

structure Restricts (g a : Tray F) (w : Books P) (k : Nat) : Prop where
  inner : ∀ i j,w.sets k i=true → w.sets k j=true → a.M i j=g.M i j
  tipOut : ∀ l∈w.cs,∀ x,w.sets l x=false →
    a.M (tip w l) x=g.M (tip w l) x ∧ a.M x (tip w l)=g.M x (tip w l)
  monotone : ∀ l∈w.cs, ¬Below w.sets k l → ∀ i,w.sets l i=true →
    exposed a w l i → exposed g w l i

variable {a₁ a₂ : Tray F}

omit [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem Restricts.trans (l : Restricts g a₁ w k) (r : Restricts a₁ a₂ w k) :
    Restricts g a₂ w k :=
  ⟨fun i j p q=>(r.inner i j p q).trans (l.inner i j p q),
   fun x m i e=>⟨(r.tipOut x m i e).1.trans (l.tipOut x m i e).1,
      (r.tipOut x m i e).2.trans (l.tipOut x m i e).2⟩,
   fun _ m n _ e hit=>l.monotone _ m n _ e (r.monotone _ m n _ e hit)⟩

omit [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem Restricts.refl (g : Tray F) (w : Books P) (k : Nat) : Restricts g g w k :=
  ⟨fun _ _ _ _=>rfl,fun _ _ _ _=>⟨rfl,rfl⟩,fun _ _ _ _ _ hit=>hit⟩

omit [IntModule P] [LE P] [DecidableLE P] [DecidableEq F] in
theorem inner (off : w.sets k y=false) (mi : w.sets k i=true) (mj : w.sets k j=true) :
    (step g w k r y).M i j=g.M i j := by
  apply Classical.byContradiction
  intro chg
  rcases changed chg with ⟨rfl,_⟩|⟨rfl,_⟩ <;> grind

variable (v : Vault sc u g w) (p : Pivot g w k r) (off : w.sets k y=false)
include v p

theorem noEnclosure (m : l∈w.cs) (sub : ¬Below w.sets k l) :
    cabin w l (tip w k)=false := by
  apply Bool.eq_false_iff.mpr
  intro on
  have h := (cabin_iff.mp on).resolve_right (separate v p.key m)
  have ne : k≠l := fun e=>sub (by rw [e];exact fun _ x=>x)
  rcases v.top.lam k p.key l m with small|small|apart
  · exact sub small
  · exact Bool.false_ne_true ((exclusive v p.key).1.symm.trans
      (small _ ((shared v p.key m ne).trans h)))
  exact Bool.false_ne_true ((apart _ (exclusive v p.key).2).symm.trans h)

include off

theorem witnessOutside (m : l∈w.cs) (sub : ¬Below w.sets k l) (on : w.sets l y=true) :
    cabin w l r=false := by
  have apart : ∀ x,w.sets k x=true → w.sets l x=false := by
    rcases v.top.lam k p.key l m with small|small|apart
    · exact False.elim (sub small)
    · exact False.elim (Bool.false_ne_true (off.symm.trans (small _ on)))
    exact apart
  have ne : l≠k := fun e=>sub (by rw [e];exact fun _ x=>x)
  apply Bool.eq_false_iff.mpr
  intro inL
  rcases cabin_iff.mp inL with x|x
  · exact Bool.false_ne_true ((apart _ p.inside).symm.trans x)
  have inside : w.sets k (tip w l)=true :=
    (shared v m p.key ne).symm.trans (x ▸ p.inside)
  exact Bool.false_ne_true ((apart _ inside).symm.trans (exclusive v m).2)

theorem incidence (m : l∈w.cs) (sub : ¬Below w.sets k l) (mi : w.sets l i=true)
    (hit : exposed (step g w k r y) w l i) : exposed g w l i := by
  obtain ⟨j,out,hit⟩ := hit
  by_cases old : Touch g.M i j
  · exact ⟨j,out,old⟩
  rcases hit with lft|rgt
  · have ne : (step g w k r y).M i j≠g.M i j :=
      fun e=>old (.inl (e ▸ lft))
    rcases changed ne with ⟨rfl,_,nz⟩|⟨_,nz,_⟩
    · exact ⟨r,witnessOutside v p off m sub mi,.inl nz⟩
    exact ⟨tip w k,noEnclosure v p m sub,.inl nz⟩
  have ne : (step g w k r y).M j i≠g.M j i :=
    fun e=>old (.inr (e ▸ rgt))
  rcases changed ne with ⟨_,nz,_⟩|⟨rfl,_,nz⟩
  · exact ⟨tip w k,noEnclosure v p m sub,.inr nz⟩
  exact ⟨r,witnessOutside v p off m sub mi,.inr nz⟩

theorem restrict : Restricts g (step g w k r y) w k :=
  ⟨fun _ _ a b=>inner off a b,fun _ m _ e=>tipFixed v p off m e,
   fun _ m s _ e=>incidence v p off m s e⟩

#print axioms incidence
#print axioms restrict
end Gauge
end Reopen
end Exit
end PortChart

