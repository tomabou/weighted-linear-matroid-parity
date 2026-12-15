import ForestSupport

/-!
Internal edges of the new group involving the bud are exactly the
dummy pair. Any nonzero entry within an ordinary untouched line must
instead belong to an old source cut.
-/
namespace ForestLine
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ParityBud ParityBridge ParityLayout ParityProjection ParityInsert
  ParityPriceMotion
namespace Post
variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z} {i j : Nat} (q : Post w)

theorem outsideTable (hi : i/2 ∈ ids u) (hj : j/2 ∈ ids u)
    (ex : ¬ q.lines (i/2)) (ey : ¬ q.lines (j/2)) : q.table i j = t.M i j := by
  rcases q.pivot with ⟨root,_⟩|⟨r,g,pa,pg,_⟩
  · rw [table,root]
  by_cases row : r.val ∈ t.B
  · simp only [table,pa,pg,ite_eq_left row,create,Bool.false_eq_true,↓reduceIte,ParityInsert.border,
      ite_eq_right (fresh hi).1,ite_eq_right (fresh hj).2,alpha,outside ey]
    grind
  simp only [table,pa,pg,ite_eq_right row,create,↓reduceIte,
    ParityInsert.border,ite_eq_right (fresh hj).1,ite_eq_right (fresh hi).2,alpha,outside ex]
  grind

theorem dummyGroup (d : i ∈ dr (q.ds.map q.pairAt) ∨ i ∈ dc (q.ds.map q.pairAt)) :
    q.grouped i := by
  cases h : q.parent with
  | none => simp [q.noSlots h,dr,dc] at d
  | some r =>
    refine .inr ⟨by simp [h],?_⟩
    rw [q.slotsOf h,pack] at d
    split at d
    · simpa [dr,dc] using d
    simpa [dr,dc] using d.symm

theorem outsideSelf (v : ParityPriceEvent.Valid u sc t) (nz : q.table i j ≠ 0)
    (eq : i/2 = j/2) (ex : ¬q.grouped i) : i/2 ∈ cuts u t := by
  obtain ⟨hi,_⟩ := q.allSupport v _ _ nz
  have old : i ∈ t.B :=
    (List.mem_append.mp hi).resolve_right (fun h => ex (q.dummyGroup (.inl h)))
  have ri : i/2 ∈ ids u := (live_iff u i).mp (v.part.mem_iff.mpr (List.mem_append_left _ old))
  have ei : ¬q.lines (i/2) := fun e => ex (.inl e)
  rw [q.outsideTable ri (eq ▸ ri) ei (eq ▸ ei)] at nz
  exact ParityPricePlain.internal u sc v _ _ nz eq

theorem budOnly (v : ParityPriceEvent.Valid u sc t) (gi : q.grouped (bud u))
    (gj : q.grouped j) (nz : Touch q.table (bud u) j) : q.parent ≠ none ∧ j = tip u := by
  have np := (gi.resolve_left (fun h => (fresh (q.reached _ h).1).2 rfl)).1
  refine ⟨np,?_⟩
  rcases (q.border v np).2.2 _ nz with hit|out
  · exact hit
  rcases (gj.resolve_left out).2 with h|e
  · exact h
  subst j
  obtain ⟨r,g,pa,pg,_⟩ := q.pivot.resolve_left (fun h => np h.1)
  have never : bud u ∉ t.B++t.N := by
    intro m
    exact (fresh ((live_iff u _).mp (v.part.mem_iff.mpr m))).2 rfl
  have nz' : q.table (bud u) (bud u) ≠ 0 := nz.elim id id
  obtain ⟨a,b⟩ := q.allSupport v _ _ nz'
  have old : bud u ∉ t.B ∧ bud u ∉ t.N :=
    ⟨fun m => never (List.mem_append_left _ m),fun m => never (List.mem_append_right _ m)⟩
  rw [q.slotsOf pa,pack] at a b
  have neq : bud u ≠ tip u := by unfold bud; omega
  by_cases row : r.val ∈ t.B
  · simp [row,dr,old.1,neq] at a
  simp [row,dc,old.2,neq] at b

theorem budSelf (v : ParityPriceEvent.Valid u sc t) (nz : q.table i j ≠ 0)
    (gi : q.grouped i) (gj : q.grouped j) (m : i = bud u ∨ j = bud u) :
    q.parent ≠ none ∧ ((i = tip u ∧ j = bud u) ∨ (i = bud u ∧ j = tip u)) := by
  rcases m with rfl|rfl
  · obtain ⟨np,h⟩ := q.budOnly v gi gj (.inl nz)
    exact ⟨np,.inr ⟨rfl,h⟩⟩
  obtain ⟨np,h⟩ := q.budOnly v gj gi (.inr nz)
  exact ⟨np,.inl ⟨h,rfl⟩⟩

#print axioms outsideTable
#print axioms dummyGroup
#print axioms outsideSelf
#print axioms budOnly
#print axioms budSelf
end Post
end ForestLine
