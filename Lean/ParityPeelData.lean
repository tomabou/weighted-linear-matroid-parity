import ParityPeelMixed

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Everything needed for the untouched-dummy criterion also follows from
the label and tip data used for the two passes. -/
namespace ParityPeelData
open Lean.Grind ParityRank ParityPeel ParityPeelPass ParityPeelMixed
variable {V R F : Type} [Field F]
  {M : V → V → F} {X Y D E B N : List V} {p q : Pair V}
  {xs ys : List (Gate V)} {ps : List (Pair V)}

def enc (x : Gate V) (n : Nat) : Pair V := ⟨x.row,x.col,n,inside x⟩
def sequence : List (Gate V) → List (Pair V)
  | [] => []
  | p::ws => enc p ws.length :: sequence ws

theorem maps (xs : List (Gate V)) : (sequence xs).map Pair.row = xs.map Gate.row ∧
    (sequence xs).map Pair.col = xs.map Gate.col := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    simp only [sequence,List.map_cons,ih.1,ih.2,enc]; trivial

theorem member (h : p ∈ sequence xs) :
    p.depth < xs.length ∧ ∃ x ∈ xs, p = enc x p.depth := by
  induction xs with
  | nil => simp [sequence] at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl|m
    · exact ⟨Nat.lt_succ_self _,x,List.mem_cons_self,rfl⟩
    · obtain ⟨a,y,b,c⟩ := ih m
      exact ⟨Nat.lt_succ_of_lt a,y,List.mem_cons_of_mem _ b,c⟩

def Prior (p q : Pair V) :=
  q.row ≠ p.row ∧ q.col ≠ p.col ∧ ¬ p.inside q.row ∧ ¬ p.inside q.col ∧ q.depth < p.depth

theorem ordered (o : xs.Pairwise Before) : (sequence xs).Pairwise Prior := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons p xs ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp o
    rw [sequence]
    refine List.pairwise_cons.mpr ⟨?_,ih b⟩
    intro q hq
    obtain ⟨lt,x,hx,e⟩ := member hq
    have v := a x hx
    rw [e]
    exact ⟨v.row,v.col,v.outR,v.outC,lt⟩

theorem either (o : ps.Pairwise Prior)
    (hp : p ∈ ps) (hq : q ∈ ps) (ne : q ≠ p) : Prior p q ∨ Prior q p := by
  induction ps with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp o
    rcases List.mem_cons.mp hp with e|u
    · subst x
      exact .inl (a q ((List.mem_cons.mp hq).resolve_left ne))
    · rcases List.mem_cons.mp hq with rfl|v
      · exact .inr (a _ u)
      · exact ih b u v

theorem marked (o : xs.Pairwise Before) (sec : ∀ p ∈ xs, Secure M p)
    (away : ∀ p ∈ xs, (∀ i ∈ X, ¬inside p i) ∧ (∀ i ∈ Y, ¬inside p i))
    (unmoved : ∀ p ∈ xs, p.row ∉ X ∧ p.col ∉ Y)
    (d : (xs.map Gate.row).Perm D) (e : (xs.map Gate.col).Perm E) :
    Untouched M X Y D E := by
  have g := ordered o
  refine ⟨sequence xs,?_,by rw [(maps xs).1]; exact d,by rw [(maps xs).2]; exact e⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply g.imp
    intro a b h eq
    exact h.1 (congrArg Pair.row eq.symm)
  · intro p hp
    obtain ⟨_,x,hx,v⟩ := member hp
    rw [v]; exact (sec x hx).1
  · intro p hp q hq ne c
    rcases either g hp hq ne with i|i
    · exact False.elim (c.elim i.2.2.1 i.2.2.2.1)
    · exact i.2.2.2.2
  · intro p hp
    obtain ⟨_,x,hx,v⟩ := member hp
    rw [v]
    exact away x hx
  · intro p hp
    obtain ⟨_,x,hx,v⟩ := member hp
    have distinct (q : Pair V) (hq : q ∈ sequence xs) (ne : q ≠ p) :
        q.row ≠ x.row ∧ q.col ≠ x.col := by
      have a : q.row ≠ p.row ∧ q.col ≠ p.col := by
        rcases either g hp hq ne with t|t
        · exact ⟨t.1,t.2.1⟩
        · exact ⟨Ne.symm t.1,Ne.symm t.2.1⟩
      rw [v] at a
      exact a
    have active := (sec x hx).2
    cases side : x.tipRow
    · simp only [side,Bool.false_eq_true,↓reduceIte] at active
      right
      constructor
      · intro i hi h
        rw [v] at h ⊢
        change ¬inside x i at h
        unfold inside at h
        apply active
        · grind
        · exact fun eq => (unmoved x hx).1 (eq ▸ hi)
      · intro q hq n h
        rw [v] at h ⊢
        change ¬inside x q.row at h
        unfold inside at h
        exact active q.row (by grind) (distinct q hq n).1
    · simp only [side,↓reduceIte] at active
      left
      constructor
      · intro i hi h
        rw [v] at h ⊢
        change ¬inside x i at h
        unfold inside at h
        apply active
        · grind
        · exact fun eq => (unmoved x hx).2 (eq ▸ hi)
      · intro q hq n h
        rw [v] at h ⊢
        change ¬inside x q.col at h
        unfold inside at h
        exact active q.col (by grind) (distinct q hq n).2

variable {H L Z B' N' U W J T : List V}
  (s : Labels B N B' N' D E U W J T H L Z)
  (d : Data M B B' D E U W J T xs ys)
include s in
theorem exchanged :
    (∀ i ∈ L++U, i ∈ (B++(D++U))++J ∧ i ∉ (B'++(D++T))++W) ∧
    (∀ i ∈ Z++W, i ∈ (B'++(D++T))++W ∧ i ∉ (B++(D++U))++J) := by
  have first := split_before s
  have last := split_after s
  constructor
  · intro i hi
    have e : i ∈ (L++U)++J := List.mem_append.mpr (.inl hi)
    have old := first.mem_iff.mpr (List.mem_append.mpr (.inr e))
    refine ⟨old,?_⟩
    intro b
    rcases List.mem_append.mp (last.mem_iff.mp b) with c|c
    · exact ParityBridge.no_overlap (first.nodup_iff.mp s.before) e c
    · exact outside s i c old
  · intro i hi
    have e : i ∈ (Z++W)++T := List.mem_append.mpr (.inl hi)
    exact ⟨last.mem_iff.mpr (List.mem_append.mpr (.inr e)),outside s i e⟩

include s d in
theorem ghost (rows : (xs.map Gate.row).Perm D) (cols : (xs.map Gate.col).Perm E) :
    Untouched M (L++U) (Z++W) D E := by
  refine marked (List.pairwise_append.mp d.order).1 d.active ?_ ?_ rows cols
  · intro p hp
    obtain ⟨a,b⟩ := d.outside p hp
    exact ⟨fun i hi => a i ((exchanged s).1 i hi).1 ((exchanged s).1 i hi).2,
      fun i hi => b i ((exchanged s).2 i hi).1 ((exchanged s).2 i hi).2⟩
  · intro p hp
    obtain ⟨a,b⟩ := d.old p hp
    exact ⟨fun h => ((exchanged s).1 _ h).2 (by simp [a]),
      fun h => d.separate _ b ((exchanged s).2 _ h).1⟩

#print axioms maps
#print axioms member
#print axioms ordered
#print axioms either
#print axioms marked
#print axioms exchanged
#print axioms ghost
end ParityPeelData
