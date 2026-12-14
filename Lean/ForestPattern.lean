import ForestPulse

/-!
The combinatorial part of an arbitrary prefix between the first
ordinary contraction and the next collision. This relation additionally
permits discoveries at later prices. It is used only for shape; the
stronger chronology below will certify the actual tight contacts.
-/
namespace ForestLine.Post
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ParityPriceMotion ParityBud ParityGuard ParityClipRay
variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z} {i : Nat} {R : Nat → Prop} {L : List Nat} {q : Post w}

inductive Pattern (q : Post w) : (Nat → Prop) → List Nat → Prop where
  | seed {R : Nat → Prop} {L : List Nat} (pre : q.Reach R L) : Pattern q R L
  | add {R : Nat → Prop} {L : List Nat} {g : Nat} (prev : Pattern q R L) (hg : g/2 ∈ L) :
      Pattern q (fun x => R x ∨ x = mate g) (L.erase (g/2))

namespace Pattern
theorem keep (h : q.Pattern R L) : ∀ i, q.initial i → R i := by
  induction h with
  | seed run => exact q.keep run
  | add _ _ ih => exact fun _ m => .inl (ih _ m)

theorem nodup (h : q.Pattern R L) : L.Nodup := by
  induction h with
  | seed run => obtain ⟨b⟩ := q.model run; exact b.nodup
  | add _ _ ih => exact ih.erase _

theorem idle (h : q.Pattern R L) : ∀ i ∈ L, i ∈ ids u ∧ ¬q.lines i := by
  induction h with
  | seed run => exact passive run
  | add _ _ ih => exact fun _ m => ih _ (List.erase_subset m)

theorem axes (h : q.Pattern R L) : ∀ i, R i → i/2 ∈ ids u ∧ i/2 ∉ L := by
  induction h with
  | seed run => exact active run
  | @add S L g prev hg ih =>
    rintro x (m|rfl)
    · exact ⟨(ih _ m).1,fun n => (ih _ m).2 (List.erase_subset n)⟩
    rw [(partner g).1]
    exact ⟨(prev.idle _ hg).1,fun m => (prev.nodup.mem_erase_iff.mp m).1 rfl⟩

theorem pair (h : q.Pattern R L) (hi : i/2 ∈ ids u) (ex : ¬q.lines (i/2))
    (ns : source t.B (i/2) = false) (done : i/2 ∉ L) :
    R i ↔ ¬R (mate i) := by
  induction h with
  | seed run => exact q.senderPair run hi ex ns done
  | @add S L g prior hg ih =>
    have pi := partner i
    have pg := partner g
    by_cases e : i/2 = g/2
    · have no : ¬S i := fun m => (prior.axes _ m).2 (e.symm ▸ hg)
      have no' : ¬S (mate i) := by
        intro m
        apply (prior.axes _ m).2
        rwa [pi.1,e]
      simp only [or_iff_right no,or_iff_right no']
      omega
    have old := ih (fun m => done (prior.nodup.mem_erase_iff.mpr ⟨e,m⟩))
    have no : i ≠ mate g := by omega
    have no' : mate i ≠ mate g := by omega
    simpa only [or_iff_left no,or_iff_left no'] using old

theorem covered (h : q.Pattern R L) (m : q.covered i) : q.positive R i := by
  rcases m with m|m
  · exact .inr m
  exact .inl (h.keep _ (.inr ((plus u t.B z.h z.forest i).mpr
    ⟨(List.mem_filter.mp m).1,.inl (enabled u t _ m).2⟩)))

theorem speed (h : q.Pattern R L) (i : Nat) :
    Speed q.area q.cs q.turn (q.vertex R L) (q.duty R L) i := by
  unfold Speed
  rw [q.oneLayer]
  by_cases m : q.covered i
  · exact .inr ⟨.minus,ite_eq_left m,ite_eq_left m,q.plusAt.mpr (h.covered m)⟩
  exact .inl ⟨ite_eq_right m,(ite_eq_right m).symm⟩

theorem bud (h : q.Pattern R L) : q.vertex R L (ForestLine.bud u) = .minus := by
  have no : ¬q.positive R (ForestLine.bud u) := by
    rintro (m|m)
    · exact (fresh (h.axes _ m).1).2 rfl
    exact q.budOff (.inl m)
  have absent : ForestLine.bud u / 2 ∉ L :=
    fun m => (fresh (u:=u) (k:=ForestLine.bud u) (h.idle _ m).1).2 rfl
  rw [vertex,ite_eq_right q.budOff,duty,ite_eq_right no,ite_eq_right absent]
#print axioms keep
#print axioms nodup
#print axioms idle
#print axioms axes
#print axioms pair
#print axioms covered
#print axioms speed
#print axioms bud

end Pattern
end ForestLine.Post
