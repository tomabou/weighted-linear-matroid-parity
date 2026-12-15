import PortChartMotionCap

/-! A matched source can never be fused into a non-normal cut in the single-port reduction. A fork arm of length zero uses the triggering contact; a nonempty one uses the actual parent-to-gate link, so the silent endpoint cannot be either fork origin. -/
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

open ParitySenderTrack (start Way)
namespace Plain
omit [DecidableEq F] [DecidableLE P] in
theorem oneSender (p : Plain u a mark) (v : a.LiveState sc)
    (si : a.s.g.role i=.plus) (sj : a.s.g.role j=.plus)
    (root : a.s.prev (a.s.g.block i)=none) (eq : a.s.g.block i=a.s.g.block j)
    (hi : ¬Silent a i) (hj : ¬Silent a j) : i=j := by
  have m := p.root i si root
  obtain ⟨e,he,both⟩ := p.tiny i (v.live si) m
  have l := (both _ (v.live si)).mp rfl
  have r := (both _ (v.live sj)).mp eq.symm
  by_cases e₁ : i=j
  · exact e₁
  have x : a.s.g.block e.1=a.s.g.block i := by grind
  have y : a.s.g.role e.1=.plus := by grind
  have q := p.align e he (x.symm ▸ m)
  rcases q with ⟨_,_,z⟩|⟨_,_,_,_,silent⟩
  · exact False.elim (by grind)
  have silent' : i≠e.2 := fun n=>hi (n.symm ▸ silent)
  have silent'' : j≠e.2 := fun n=>hj (n.symm ▸ silent)
  grind

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
omit [DecidableEq F] [DecidableLE P] in
theorem speaks {xs : List Nat} (v : a.LiveState sc)
    (path : Way v.family i xs j) (hit : Touch a.shelf.M j l) : ¬Silent a i := by
  intro quiet
  cases path with
  | last _ => exact quiet _ hit
  | next sw e _ => exact quiet _ (v.links _ _ sw e)

omit [DecidableEq F] [DecidableLE P] in
theorem normal (p : Plain u a mark) (v : a.LiveState sc) (f : Fork v.family i j c)
    (hit : Touch a.shelf.M i j) : ∃ r,a.s.before c=some r := by
  unfold Book.before Cutout.parent
  split
  · exact ⟨_,rfl⟩
  next ne =>
    cases e : a.s.prev (a.s.g.block c.i) with
    | none =>
      exact False.elim (ne (p.oneSender v (ParitySenderTrack.start f.left) (ParitySenderTrack.start f.right) e f.share
        (speaks v f.left hit) (speaks v f.right hit.symm)))
    | some r => exact ⟨r,rfl⟩

omit [DecidableLE P] in
theorem indexed [DecidableEq P] (p : Plain u a mark) (v : a.LiveState sc)
    (hit : a.meet=some (i,j)) (same : a.ancestorAt i=a.ancestorAt j) :
    ∃ r,a.s.before (a.indexedFork i j)=some r :=
  p.normal v (v.forkRead hit same) (v.found hit).2.2

#print axioms oneSender
#print axioms indexed
end Plain
end Exit
end PortChart
