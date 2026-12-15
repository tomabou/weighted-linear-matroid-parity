import BoardPageReentry
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityBud ParityConnectGate ParityPeelPass
  ForestLine.Executable
open ForestLine (Touch)
open Reopen Reopen.Gauge Reopen.Gauge.Heritage Reopen.Gauge.Mixed
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7100
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w : Books P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {h : Harvest F P}
  {k l i j x y : Nat} {L : List Nat}

open PortPivot ParityLayout ParityBridge
open ParityTight (sep_symm)
open Reopen.Gauge.Spine (depths)
open ForestLine.CutShear (triangle)
namespace Reopen.Gauge.Watch
variable {g : Tray F} {r z : Nat} {todo : List Nat}
variable (v : Vault sc u g w) (p : Pivot g w k r)
  (off : w.sets k z=false)
  (tie : sep w.sets w.q w.cs x y = w.p x+w.p y)
  (avoid : w.sets k x=true → w.sets k y=false →
    H w x≠ -(w.p (tip w k)+depths w (tip w k)))
  (other : w.sets k y=true → w.sets k x=false →
    H w y≠ -(w.p (tip w k)+depths w (tip w k)))



include v p tie avoid
theorem clash (out : w.sets k y=false) (hit : Touch g.M y r)
    (adj : Touch g.M (tip w k) x) : False := by
  have b : sep w.sets w.q w.cs (tip w k) x ≤ w.p (tip w k)+w.p x := by
    rcases adj with left|right
    · exact v.dual _ _ left
    rw [sep_symm,AddCommMonoid.add_comm]
    exact v.dual _ _ right
  have a := paid v p out hit
  have z₀ := triangle (S:=w.sets) (q:=w.q) (cs:=w.cs)
    (fun l m=>(v.strict l m).1) y (tip w k) x
  have eq := (sep_symm w.sets w.q w.cs y x).trans tie
  have inner : w.sets k x=true := by
    apply Classical.byContradiction
    intro no
    have same := out.trans (Bool.eq_false_iff.mpr no).symm
    have dif : w.sets k (tip w k)≠w.sets k x :=
      fun e=>no (e.symm.trans (exclusive v p.key).2)
    have strict := ForestLine.CutShear.strict
      (fun l m=>(v.strict l m).1) p.key (v.strict _ p.key) same dif
    grind only
  have cost := (Docket.vault v).inside p.key inner
  apply avoid inner out
  change w.p x-depths w x=_
  grind only

include other off
theorem stepFixed : (step g w k r z).M x y=g.M x y := by
  apply Classical.byContradiction
  intro chg
  rcases changed chg with ⟨e,a,b⟩|⟨e,a,b⟩
  · subst z
    have rev : sep w.sets w.q w.cs y x = w.p y+w.p x := by
      rw [sep_symm,AddCommMonoid.add_comm];exact tie
    exact clash v p rev other off (.inl b) (.inl a)
  subst z
  exact clash v p tie avoid off (.inr b) (.inr a)

omit off in
theorem runFixed (outside : ∀z∈L,w.sets k z=false) :
    (run g w k r L).M x y=g.M x y := by
  induction L generalizing g with
  | nil => rfl
  | cons z zs ih =>
    have e := outside _ List.mem_cons_self
    have q := p.persists (restrict v p e) (exclusive v p.key).2
    exact (ih (vault v p e) q (fun _ h=>outside _ (List.mem_cons_of_mem _ h))).trans
      (stepFixed v p e tie avoid other)

omit off in
theorem clearFixed : (clear g w k r).M x y=g.M x y := by
  refine runFixed v p tie avoid other ?_
  intro z m
  simpa only [Bool.not_eq_true'] using (List.mem_filter.mp m).2

end Reopen.Gauge.Watch

#print axioms Reopen.Gauge.Watch.clearFixed
end PortChart.Exit
