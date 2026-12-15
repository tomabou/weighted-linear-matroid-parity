import BoardSwing
/-!
Exact masked-Schur rerouting. For every old child of a retiring bud,
a surviving tight same-height interior endpoint adjacent to the tip
takes over its gate. Cancellation is ruled out by the *preceding*
strictly positive clock advance: the candidate and gate were both
minus in distinct blocks. This lemma does not itself produce the
interior endpoint or the full entry-to-tip walk.
-/
namespace BoardCalendar
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable
  ParityBud RebuildGeometry RebuildLive RebuildBorderShape
  RebuildRetire RebuildBorder
open ForestLine (Touch)
open RebuildMove (bud tip)
variable {F P : Type} [Field F]
  {M : Nat → Nat → F} {s : Log F P} {c : Shelf F} {a : Desk F P}
  {i j x y r d t k : Nat}

theorem leftOf (sp : c.Sparse) (p : c.M r d ≠ 0) (m : Touch c.M r j) :
    c.M r j ≠ 0 := by
  rcases m with m | m
  · exact m
  exact False.elim ((List.nodup_append.mp sp.1).2.2 _ (sp.2 _ _ p).1 _ (sp.2 _ _ m).2 rfl)

theorem rightOf (sp : c.Sparse) (p : c.M r d ≠ 0) (m : Touch c.M d i) :
    c.M i d ≠ 0 := by
  rcases m with m | m
  · exact False.elim ((List.nodup_append.mp sp.1).2.2 _ (sp.2 _ _ m).1 _ (sp.2 _ _ p).2 rfl)
  exact m

theorem schurHit (sp : c.Sparse) (p : c.M r d ≠ 0) (l : Touch c.M d i)
    (u : Touch c.M r j) (zero : ¬Touch c.M i j) : schur c.M r d i j ≠ 0 := by
  have q : c.M i j = 0 := Classical.byContradiction (fun h => zero (.inl h))
  have v := leftOf sp p u
  have w := rightOf sp p l
  rw [schur,q,Field.div_eq_mul_inv]
  have inv := Field.mul_inv_cancel p
  intro z
  have := congrArg (fun z => z * c.M r d) z
  have no : c.M r j * c.M i d ≠ 0 := by grind
  apply no
  calc
    _ = c.M r j * c.M i d * (c.M r d * (c.M r d)⁻¹) := by rw [inv]; grind
    _ = 0 := by grind

variable [IntModule P] {b : RebuildLive.State F (Lex P)}
  {m : k ∈ b.w.keys}

theorem redirect (ds : Displays s b) (sp : s.desk.shelf.Sparse)
    (br : Border (retired b k m) b k)
    (hi : i ∈ (retired b k m).w.panel) (hj : j ∈ (retired b k m).w.panel)
    (old : Touch s.desk.shelf.M (bud b.w k) i)
    (inside : Touch s.desk.shelf.M (tip b.w k) j)
    (no : ¬Touch s.desk.shelf.M i j) : Touch (retired b k m).M i j := by
  have pay : s.desk.shelf.M (R b k) (C b k) ≠ 0 := by rw [ds.matrix]; exact br.nz
  unfold bud at old; unfold tip at inside
  by_cases side : b.w.S k (b.w.t k).1 = true
  · rw [ite_eq_left side] at old inside
    have val := schurHit sp pay old inside no
    rw [ds.matrix] at val
    exact .inl (fun z => val ((br.sch i hi j hj).trans z))
  rw [ite_eq_right side] at old inside
  have val := schurHit sp pay inside old (fun e => no e.symm)
  rw [ds.matrix] at val
  exact .inr (fun z => val ((br.sch j hj i hi).trans z))

variable [LE P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {δ : Lex P}

theorem separated (v : a.LiveState sc) (pos : 0 < δ)
    (mi : a.s.g.role i = .minus) (mj : a.s.g.role j = .minus)
    (off : Outside a.s.g i j)
    (tight : (a.bump δ).s.g.h i + (a.bump δ).s.g.h j = 0) :
    ¬Touch a.shelf.M i j := by
  intro hit
  have old := v.across off hit
  change move (a.s.g.role i) (a.s.g.h i) δ + move (a.s.g.role j) (a.s.g.h j) δ = 0 at tight
  rw [mi,mj,move,move] at tight
  grind only

omit [Std.IsLinearOrder P] [OrderedAdd P] in
theorem receiverMinus (v : a.LiveState sc) (sx : a.s.g.role x = .plus)
    (parent : a.s.prev (a.s.g.block x) = some d) :
    a.s.g.role (a.s.gate (a.s.g.block x)) = .minus := by
  have ext := v.book.entrance sx parent
  have ni := v.notIdle ext.1
  have np := (v.book.parent _ _ sx parent).2.2.1
  cases h : a.s.g.role (a.s.gate (a.s.g.block x)) <;> grind only

theorem child (v : s.desk.LiveState sc) (pos : 0 < δ)
    (ds : Displays (s.tick δ) b) (br : Border (retired b k m) b k)
    (sx : s.desk.s.g.role x = .plus)
    (pa : s.desk.s.prev (s.desk.s.g.block x) = some (bud b.w k))
    (hi : s.desk.s.gate (s.desk.s.g.block x) ∈ (retired b k m).w.panel)
    (hj : j ∈ (retired b k m).w.panel)
    (inside : Touch s.desk.shelf.M (tip b.w k) j)
    (minus : s.desk.s.g.role j = .minus)
    (same : s.desk.s.g.block j = s.desk.s.g.block (bud b.w k))
    (price : (s.desk.bump δ).s.g.h j = (s.desk.bump δ).s.g.h (bud b.w k)) :
    let i := s.desk.s.gate (s.desk.s.g.block x)
    Touch (retired b k m).M j i ∧ BoardHeight.h (retired b k m) j +
      BoardHeight.h (retired b k m) i = 0 := by
  let i := s.desk.s.gate (s.desk.s.g.block x)
  have bound := v.book.parent _ _ sx pa
  have miss := receiverMinus v sx pa
  obtain ⟨_,gi,hi0⟩ := v.receives sx pa
  have off : Outside s.desk.s.g i j := by
    change s.desk.s.g.block (s.desk.s.gate (s.desk.s.g.block x)) ≠ _
    rw [gi,same]
    exact fun e => Nat.ne_of_gt bound.2.1 (congrArg s.desk.s.depth e)
  have eq : (s.desk.bump δ).s.g.h i + (s.desk.bump δ).s.g.h j = 0 := by
    rw [price]
    change move (s.desk.s.g.role i) (s.desk.s.g.h i) δ +
      move (s.desk.s.g.role (bud b.w k)) (s.desk.s.g.h (bud b.w k)) δ = 0
    rw [show s.desk.s.g.role i = .minus from miss,bound.1,move,move]
    change s.desk.s.g.h (bud b.w k) + s.desk.s.g.h i = 0 at hi0
    grind only
  have gap := separated v pos miss minus off eq
  have hit := redirect ds v.sparse br hi hj (v.links _ _ sx pa) inside gap
  refine ⟨hit.symm,?_⟩
  rw [← BoardHeight.extend br hj,← BoardHeight.extend br hi,
      ← ds.height j (insidePanel br.toExt hj),← ds.height _ (insidePanel br.toExt hi),
      AddCommMonoid.add_comm]
  exact eq

#print axioms schurHit
#print axioms redirect
#print axioms separated
#print axioms child
end BoardCalendar
