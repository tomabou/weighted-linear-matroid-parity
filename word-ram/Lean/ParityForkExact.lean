import ParityPriceRise
import ParityGrowthTilt
import ParityBranch

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-!
Exclude every long single-arm collision at a shared exit, without a
queue-order hypothesis. Applicable to the retained-parent search up to
the first collision, including source self-cuts.
-/
namespace ParityForkExact
open Lean.Grind ParityCode ParityGrowth ParityGrowthLift ParityGrowthSolve
  ParityGrowthFork ParitySenderTrack ParityGuard ParityUnits ParityPrice
  ParityCollision ParityDefect
variable {F P : Type} (u : Input F P)
  [IntModule P] [LE P] [DecidableLE P] [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  (sc : Scalars P) {t : ParityInit.Table Nat F} {z : Result P}
  (even : u.m%2 = 0) (pos : 0 < defect t.B (lines u))
  (v : ParityPriceEvent.Valid u sc t) (w : Certificate u sc t z)
  (out : ParityGrowthSolve.run u sc t = some z)

include even pos v w out in
theorem short {i x : Nat} {xs : List Nat} (p : Way (newUnits u sc w) i xs x)
    (op : i ∈ t.B ↔ x ∉ t.B) (eq : z.h i + z.h x = 0) :
    xs.length = 1 := by
  have actual (j r : Nat) (s : (extendFrame u t z).role j = .plus)
      (e : (newUnits u sc w).prev ((extendFrame u t z).block j) = some r) :
      z.forest.parent (j/2) = some r := by
    rw [saved u (t:=t) (z:=z) s] at e
    exact e
  apply ParityBranch.forced t.B (fun j => z.forest.gate (j/2)) _ _ _ p op eq
  · intro i j s e
    exact ParityPriceRise.link u sc v w i j s (actual _ _ s e)
  · intro i j k sj sk e f
    exact ParityPriceRise.rise u sc v w i j k sj sk (actual _ _ sj e) (actual _ _ sk f)
  · intro i j s e
    exact ParityGrowthTilt.tilt u sc even pos v out i j s (actual _ _ s e)

include v w in
theorem ends :
    (z.x ∈ t.B ↔ z.y ∉ t.B) ∧ z.h z.x + z.h z.y = 0 := by
  obtain ⟨⟨ne,sx,sy⟩,edge,_⟩ := ParitySenderScan.found _ _
    (ParityExplore.dis (valid u sc v w)) (meet u sc v w)
  have diff : z.x/2 ≠ z.y/2 := by
    change (extendFrame u t z).block z.x ≠ (extendFrame u t z).block z.y at ne
    rw [saved u (t:=t) (z:=z) sx,saved u (t:=t) (z:=z) sy] at ne
    exact ne
  obtain ⟨nz,price⟩ := (ParityPricePlain.crossing u (t:=t) (h:=z.h) (τ:=z.time) diff).mp edge
  refine ⟨?_,price⟩
  rcases nz with ⟨_,_,a⟩|⟨_,_,a⟩
  · have b := ParityPriceEvent.split u sc v _ _ a
    exact iff_of_true b.1 b.2.1
  · have b := ParityPriceEvent.split u sc v _ _ a
    exact iff_of_false b.2.1 (fun h => h b.1)

include even pos v w out in
theorem proper {i j : Nat} {xs ys : List Nat}
    (c : Cut (newUnits u sc w) z.x z.y i j xs ys)
    (shared : i=j) (notImmediate : immediate z = false) :
    xs ≠ [] ∧ ys ≠ [] := by
  subst j
  obtain ⟨op,eq⟩ := ends u sc v w
  have far : xs.length + ys.length ≠ 1 := by
    intro one
    have adj := (adjacent c).mpr ⟨rfl,one⟩
    change (newUnits u sc w).prev ((extendFrame u t z).block z.x) = some z.y ∨
      (newUnits u sc w).prev ((extendFrame u t z).block z.y) = some z.x at adj
    have sx := ParitySenderTrack.finish c.left
    have sy := ParitySenderTrack.finish c.right
    rw [saved u (t:=t) (z:=z) sx,saved u (t:=t) (z:=z) sy] at adj
    exact Bool.noConfusion ((show immediate z = true from decide_eq_true adj).symm.trans notImmediate)
  constructor
  · intro nil
    subst xs
    have l : i = z.x := by cases c.left; rfl
    have h := short u sc even pos v w out c.right (l.symm ▸ op) (l.symm ▸ eq)
    exact far (by simp [h])
  · intro nil
    subst ys
    have r : i = z.y := by cases c.right; rfl
    have h := short u sc even pos v w out c.left (by rw [r]; grind) (by rw [r]; grind)
    exact far (by simp [h])

#print axioms short
#print axioms ends
#print axioms proper
end ParityForkExact
