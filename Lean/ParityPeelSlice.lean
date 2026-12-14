import ParityPeel

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Complementary minor rules for any selected subfamily of Step 1 copies. -/
namespace ParityPeelSlice
open Lean.Grind ParityPeel ParityRank ParityBridge ParityInsertAug
variable {V F : Type} [Field F] [DecidableEq V]
  {M G : V → V → F} {X Y H L Z J T Wr Wc R C S : List V}

/-- In the old coordinates remove R from the exchanged rows and C
from the exchanged columns. The complementary post-pivot minor has
rows C and columns R, including the original signs of the chart. -/
theorem retained (hp : Product X Y S M G)
    (xs : X.Perm ((H++L)++R)) (ys : Y.Perm ((H++Z)++C)) (hr : R ⊆ S)
    (nx : X.Nodup) (ny : Y.Nodup)
    (fresh : ∀ i ∈ Z, i ∉ X)
    (reg : Free M L Z) (size : L.length = Z.length) :
    Free G C R := by
  have xo := xs.trans (spin H L R)
  have yo := spin H Z R
  have nd : ((H++Z)++R).Nodup := by
    apply yo.nodup_iff.mpr
    have old := (List.nodup_append.mp (xo.nodup_iff.mp nx)).1
    have new := (List.nodup_append.mp (List.nodup_append.mp (ys.nodup_iff.mp ny)).1).2.1
    refine List.nodup_append.mpr ⟨old,new,?_⟩
    rintro i hi j hj rfl
    exact fresh i hj (xo.mem_iff.mpr (List.mem_append.mpr (.inl hi)))
  exact complement hp ys hr (chart_basis xo yo nx nd size fresh reg)

omit [DecidableEq V] in
theorem split_tail (a b : List V) (e : J.Perm (Wr++R)) :
    (a++(b++J)).Perm ((a++(b++Wr))++R) := by
  rw [List.append_assoc a (b++Wr),List.append_assoc b Wr]
  exact (e.append_left b).append_left a

variable {B N B' N' D E U W : List V} (s : Labels B N B' N' D E U W J T H L Z)
include s in
theorem copied (hp : Product ((B++(D++U))++J) ((B'++(D++T))++W) (N'++(E++J)) M G)
    (j : J.Perm (Wr++R)) (t : T.Perm (Wc++C))
    (reg : Free M ((L++U)++Wr) ((Z++W)++Wc))
    (size : ((L++U)++Wr).length = ((Z++W)++Wc).length) : Free G C R := by
  apply retained hp ((split_before s).trans (split_tail _ _ j))
    ((split_after s).trans (split_tail _ _ t)) _ s.before s.after _ reg size
  · intro i hi
    exact List.mem_append.mpr (.inr (List.mem_append.mpr
      (.inr (j.mem_iff.mpr (List.mem_append.mpr (.inr hi))))))
  · intro i hi
    apply outside s
    rcases List.mem_append.mp hi with h|h
    · exact List.mem_append.mpr (.inl h)
    · exact List.mem_append.mpr (.inr (t.mem_iff.mpr (List.mem_append.mpr (.inl h))))

omit [DecidableEq V] in
theorem single {x y : V} (h : Free G [x] [y]) : G x y ≠ 0 := by
  intro e
  have t : ∀ v ∈ [x], dot G [y] (fun _ => 1) v = 0 := by
    intro v hv
    have h' := List.mem_singleton.mp hv
    rw [h',ParityRank.dot_cons,e]
    change (0:F)*1+0=0
    grind
  exact Field.zero_ne_one (h _ t y List.mem_cons_self).symm

include s in
theorem diagonal {x y : V}
    (hp : Product ((B++(D++U))++J) ((B'++(D++T))++W) (N'++(E++J)) M G)
    (j : J.Perm (Wr++[y])) (t : T.Perm (Wc++[x]))
    (reg : Free M ((L++U)++Wr) ((Z++W)++Wc))
    (size : ((L++U)++Wr).length = ((Z++W)++Wc).length) : G x y ≠ 0 :=
  single (copied s hp j t reg size)

#print axioms retained
#print axioms split_tail
#print axioms copied
#print axioms single
#print axioms diagonal
end ParityPeelSlice
