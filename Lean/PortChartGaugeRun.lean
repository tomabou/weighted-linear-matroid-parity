import PortChartGaugeIncidence

/-! One complete projection onto a chosen tip hyperplane, over all exterior targets. The certificate, residual source data and non-ancestor port covers survive. No new axes or prices are introduced. -/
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

structure Layout (g a : Tray F) : Prop where
  realB : a.B=g.B
  realN : a.N=g.N
  spareD : a.D=g.D
  spareE : a.E=g.E

variable {a₁ a₂ : Tray F} {xs : List Nat}

omit [Field F] [DecidableEq F] in
theorem Layout.axes (h : Layout g a₁) : a₁.axes=g.axes := by
  rw [Shelf.axes,Shelf.axes,Shelf.rows,Shelf.cols,Shelf.rows,Shelf.cols,
    h.realB,h.realN,h.spareD,h.spareE]

omit [Field F] [DecidableEq F] in
theorem Layout.trans (b : Layout g a₁) (c : Layout a₁ a₂) : Layout g a₂ :=
  ⟨c.realB.trans b.realB,c.realN.trans b.realN,c.spareD.trans b.spareD,c.spareE.trans b.spareE⟩

omit [DecidableEq F] [LE P] [DecidableLE P] [IntModule P] in
theorem runLayout (g : Tray F) (w : Books P) (k r : Nat) (xs : List Nat) :
    Layout g (run g w k r xs) := by
  induction xs generalizing g with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons y ys ih => exact Layout.trans (a₁:=step g w k r y) ⟨rfl,rfl,rfl,rfl⟩ (ih (step g w k r y))

omit [DecidableEq F] [LE P] [DecidableLE P] in
theorem Pivot.persists (p : Pivot g w k r) (same : Restricts g a₁ w k)
    (tip : w.sets k (Reopen.tip w k)=true) : Pivot a₁ w k r := by
  refine ⟨p.key,p.inside,?_,p.tight⟩
  rw [Touch,same.inner _ _ tip p.inside,same.inner _ _ p.inside tip]
  exact p.hit

omit [DecidableEq F] [LE P] [DecidableLE P] in
theorem Pivot.silent (p : Pivot g w k r) (off : w.sets k y=false)
    (no : ¬Touch g.M x r) : ¬Touch (step g w k r y).M x r := by
  have ne : r≠y := fun e=>Bool.false_ne_true (off.symm.trans (e ▸ p.inside))
  intro hit
  rcases hit with left|right
  · have chg : (step g w k r y).M x r≠g.M x r := fun e=>no (.inl (e ▸ left))
    rcases changed chg with ⟨rfl,_,nz⟩|⟨e,_⟩
    · exact no (.inl nz)
    exact ne e
  have chg : (step g w k r y).M r x≠g.M r x := fun e=>no (.inr (e ▸ right))
  rcases changed chg with ⟨e,_⟩|⟨rfl,_,nz⟩
  · exact ne e
  exact no (.inr nz)

structure Effect (sc : Scalars P) (u : Input F P) (g a : Tray F) (w : Books P)
    (k r : Nat) (xs : List Nat) : Prop extends Restricts g a w k where
  vault : Vault sc u a w
  seed : ∀ z, Residual sc u g w z → Residual sc u a w z
  cleared : ∀ y∈xs,¬Touch a.M y r
  stays : ∀ x,¬Touch g.M x r → ¬Touch a.M x r

variable [Std.IsLinearOrder P] [OrderedAdd P]
variable (v : Vault sc u g w) (p : Pivot g w k r)
include v p

theorem runGood (outside : ∀ y∈xs,w.sets k y=false) :
    Effect sc u g (run g w k r xs) w k r xs := by
  induction xs generalizing g with
  | nil => exact ⟨Restricts.refl _ _ _,v,fun _ h=>h,(fun _ m=>nomatch m),fun _ h=>h⟩
  | cons y ys ih =>
    have off := outside _ List.mem_cons_self
    have next := vault v p off
    have localHit := restrict v p off
    have part := ih next (p.persists localHit (exclusive v p.key).2)
      (fun _ m=>outside _ (List.mem_cons_of_mem _ m))
    refine ⟨localHit.trans part.toRestricts,part.vault,
      fun _ h=>part.seed _ (residual h),?_,fun _ h=>part.stays _ (p.silent off h)⟩
    intro x m
    rcases List.mem_cons.mp m with rfl|m
    · exact part.stays _ (erased v p _)
    exact part.cleared _ m

theorem done :
    Layout g (clear g w k r) ∧
    Effect sc u g (clear g w k r) w k r (support w k g.axes) ∧
    (∀ x,w.sets k x=false→¬Touch (clear g w k r).M x r) ∧
    (support w k g.axes).length ≤ g.axes.length := by
  have layout := runLayout g w k r (support w k g.axes)
  have pass := runGood v p (xs:=support w k g.axes) (by
    intro i m
    simpa only [Bool.not_eq_true'] using (List.mem_filter.mp m).2)
  refine ⟨layout,pass,?_,List.length_filter_le _ _⟩
  intro x off hit
  have m : x∈g.axes := layout.axes ▸ (Shelf.places pass.vault.grounded.sparse hit).1
  exact pass.cleared x (List.mem_filter.mpr ⟨m,by simp only [off,Bool.not_false]⟩) hit

#print axioms runGood
#print axioms done
end Gauge
end Reopen
end Exit
end PortChart

