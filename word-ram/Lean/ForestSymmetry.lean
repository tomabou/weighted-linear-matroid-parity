import ForestOutside

/-! The status of an uninterrupted ordinary line outside the new
group is entirely determined by whether it is still idle: otherwise
exactly one endpoint is a sender. -/
namespace ForestLine
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
namespace Post
variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z} {i : Nat} {R : Nat → Prop} {L : List Nat} (q : Post w)

theorem firstSender (hi : i/2 ∈ ids u) (ex : ¬q.lines (i/2)) (ns : source t.B (i/2) = false)
    (done : i/2 ∉ idle u t z) :
    q.initial i ↔ ¬ q.initial (mate i) := by
  have used : z.forest.parent (i/2) ≠ none :=
    fun no => done (List.mem_filter.mpr ⟨hi,decide_eq_true ⟨ns,no⟩⟩)
  obtain ⟨r,hp⟩ := Option.ne_none_iff_exists'.mp used
  have gate := (w.law.ok (i/2) r hp).2.2.1
  have both : ∀ a, a/2 = i/2 → (q.initial a ↔ a ≠ z.forest.gate (i/2)) := by
    intro a e
    have no : ¬q.node.live a := fun h => ex (e ▸ ((q.exactLive _).mp h).1)
    rw [initial,or_iff_right no,plus,e]
    exact ⟨fun h => (h.2.resolve_left (by rw [ns]; decide)).2,
           fun ne => ⟨hi,.inr ⟨used,ne⟩⟩⟩
  rw [both i rfl,both _ (partner i).1]
  have h := partner i
  omega

theorem senderPair (run : q.Reach R L) (hi : i/2 ∈ ids u)
    (ex : ¬q.lines (i/2)) (ns : source t.B (i/2) = false) (done : i/2 ∉ L) :
    R i ↔ ¬R (mate i) := by
  induction run with
  | start => exact q.firstSender hi ex ns done
  | @add S L x g prior _ hg _ ih =>
    have pi := partner i
    have pg := partner g
    by_cases e : i/2 = g/2
    · have no : ¬S i := fun m => (active prior i m).2 (e.symm ▸ hg)
      have no' : ¬S (mate i) := by
        intro m
        apply (active prior _ m).2
        rwa [pi.1,e]
      simp only [or_iff_right no,or_iff_right no']
      omega
    obtain ⟨b⟩ := q.model prior
    have old := ih (fun m => done (b.nodup.mem_erase_iff.mpr ⟨e,m⟩))
    have no : i ≠ mate g := by omega
    have no' : mate i ≠ mate g := by omega
    simpa only [or_iff_left no,or_iff_left no'] using old

#print axioms firstSender
#print axioms senderPair
end Post
end ForestLine
