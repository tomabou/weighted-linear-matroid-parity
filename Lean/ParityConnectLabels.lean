import ParityConnectSlots

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The exchange layout is specified by one global distinctness check,
an old and a new ordering of the same real elements, and equal dummy counts. -/
namespace ParityConnectLabels
open Lean.Grind ParityPeelPass ParityConnectGate ParityConnectSlots ParityPeelMixed
variable {V F : Type} {B N B' N' D E U W J T H L Z : List V}
    {xs ys : List (Gate V)}

structure Layout (B N B' N' D E U W J T H L Z : List V) : Prop where
  old : B.Perm (H++L)
  new : B'.Perm (H++Z)
  live : (B'++N').Perm (B++N)
  enter : Z ⊆ N
  paired : U.length = W.length
  nd : ((B++N)++(D++E)++(U++W)++(J++T)).Nodup

variable (z : Layout B N B' N' D E U W J T H L Z)
include z

theorem allAfter : ((B'++N')++(D++E)++(U++W)++(J++T)).Nodup :=
  (((z.live.append_right _).append_right _).append_right _).nodup_iff.mpr z.nd

theorem labels : ParityPeel.Labels B N B' N' D E U W J T H L Z := by
  have v := z.nd
  have w := allAfter z
  simp only [List.nodup_append,List.mem_append] at v w
  refine ⟨z.old,z.new,z.live,z.enter,?_,?_,?_,?_,?_,z.paired,?_⟩ <;>
    simp only [List.nodup_append,List.mem_append] <;> grind

theorem separate : ∀ j ∈ N'++(E++J), j ∉ (B'++(D++T))++W := by
  have w := allAfter z
  simp only [List.nodup_append,List.mem_append] at w ⊢
  grind

theorem fresh : ∀ t ∈ T, t ∉ N++(E++W) := by
  have w := z.nd
  simp only [List.nodup_append,List.mem_append] at w ⊢
  grind

theorem dummies (dx : xs.map Gate.row = D) (ex : xs.map Gate.col = E)
    (ty : ys.map Gate.row = T) (jy : ys.map Gate.col = J) : (names (xs++ys)).Nodup := by
  have w := z.nd
  simp only [names,List.map_append,dx,ex,ty,jy]
  simp only [List.nodup_append,List.mem_append] at w ⊢
  grind

theorem away (p : Gate V)
    (outside : ∀ i ∈ (L++U)++(Z++W), ¬inside p i)
    (newAway : ∀ i ∈ J++T, ¬inside p i) :
    Away p ((B++(D++U))++J) ((B'++(D++T))++W) := by
  have old := fun i => z.old.mem_iff (a:=i)
  have added := fun i => z.new.mem_iff (a:=i)
  unfold Away
  simp only [List.mem_append] at old added outside newAway ⊢
  grind

theorem support [Field F] (M : V → V → F) :
    ParityAugment.Realizes (ParityNonzero.edge M (B++(D++U)) (N++(E++W))) M (L++U) (Z++W) := by
  have l : L++U ⊆ B++(D++U) := by
    intro x h
    rcases List.mem_append.mp h with a|a
    · exact List.mem_append.mpr (.inl (z.old.mem_iff.mpr (List.mem_append.mpr (.inr a))))
    · simp [a]
  have r : Z++W ⊆ N++(E++W) := by
    intro x h
    rcases List.mem_append.mp h with a|a
    · exact List.mem_append.mpr (.inl (z.enter a))
    · simp [a]
  have nd : ∀ i ∈ B++(D++U), i ∉ N++(E++W) :=
    fun _ h n => (labels z).sep _ n (List.mem_append.mpr (.inl h))
  intro i hi j hj
  have ll (x : V) (hx : x ∈ (L++U)++(Z++W)) : x ∈ B++(D++U) ↔ x ∈ L++U :=
    ⟨fun e => (List.mem_append.mp hx).resolve_right (fun n => nd _ e (r n)),fun e => l e⟩
  have rr (x : V) (hx : x ∈ (L++U)++(Z++W)) : x ∈ N++(E++W) ↔ x ∈ Z++W :=
    ⟨fun e => (List.mem_append.mp hx).resolve_left (fun n => nd _ (l n) e),fun e => r e⟩
  unfold ParityNonzero.edge
  rw [ll _ hi, ll _ hj, rr _ hi, rr _ hj]

#print axioms allAfter
#print axioms labels
#print axioms separate
#print axioms fresh
#print axioms dummies
#print axioms away
#print axioms support
end ParityConnectLabels
