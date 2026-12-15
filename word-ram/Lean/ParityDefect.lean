import ParityPeel
import ParityLayout

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace ParityDefect
open ParityBud ParityLayout ParityPeel
variable {V : Type} [DecidableEq V]
  {B N B' N' D E U W J T H L Z P C : List V} {G : Pairs V}

def single (B : List V) (e : V × V) : Bool :=
  (decide (e.1 ∈ B)) ^^ (decide (e.2 ∈ B))

def defect (B : List V) (G : Pairs V) := (G.filter (single B)).length

def AP1 (B P : List V) (G : Pairs V) : Prop :=
  ∃ a b, a ≠ b ∧ G.filter (single P) = [a,b] ∧
    single B a = true ∧ single B b = true

theorem toggle (s : Labels B N B' N' D E U W J T H L Z) (x : V) :
    decide (x ∈ B') = (decide (x ∈ B) ^^ decide (x ∈ L ++ Z)) := by
  have hb := (List.nodup_append.mp (List.nodup_append.mp s.before).1).1
  have hl := (List.nodup_append.mp (s.old.nodup_iff.mp hb)).2.2
  have old := s.old.mem_iff (a := x)
  have new := s.new.mem_iff (a := x)
  have hz : x ∈ Z → x ∉ B := by
    intro h k
    exact s.sep x (List.mem_append_left _ (s.inside h))
      (List.mem_append_left _ (List.mem_append_left _ k))
  have hd : x ∈ H → x ∉ L := fun h k => hl x h x k rfl
  simp only [List.mem_append] at old new ⊢
  by_cases h : x ∈ H <;> by_cases l : x ∈ L <;> by_cases z : x ∈ Z <;>
    simp_all

theorem toggle_pair (s : Labels B N B' N' D E U W J T H L Z) (e : V × V) :
    single B' e = (single B e ^^ single (L ++ Z) e) := by
  unfold single
  rw [toggle s, toggle s]
  generalize decide (e.1 ∈ B) = a
  generalize decide (e.2 ∈ B) = b
  generalize decide (e.1 ∈ L ++ Z) = c
  generalize decide (e.2 ∈ L ++ Z) = d
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem account (s : Labels B N B' N' D E U W J T H L Z)
    (h : ∀ e ∈ G, single (L++Z) e = true → single B e = true) :
    defect B G = defect B' G + defect (L++Z) G := by
  induction G with
  | nil => rfl
  | cons e g ih =>
    have he := h e (by simp)
    have hh := ih (fun f hf => h f (by simp [hf]))
    unfold defect at hh ⊢
    simp only [List.filter_cons, toggle_pair s]
    cases a : single B e <;> cases b : single (L++Z) e
    · simp [hh]
    · exact False.elim (Bool.false_ne_true (a.symm.trans (he b)))
    · simp [hh, Nat.add_right_comm]
    · simp [hh,Nat.add_assoc]

theorem decrease (s : Labels B N B' N' D E U W J T H L Z)
    (p : AP1 B (L++Z) G) : defect B G = defect B' G + 2 := by
  obtain ⟨a,b,_,eq,ha,hb⟩ := p
  rw [account s]
  · simp [defect,eq]
  intro e he h
  have m := List.mem_filter.mpr (And.intro he h)
  rw [eq] at m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl|rfl
  · exact ha
  · exact hb

def pick (B : List V) (e : V × V) := if e.1 ∈ B then e.1 else e.2

theorem pick_sub (B : List V) (G : Pairs V) : (G.map (pick B)).Sublist (ends G) := by
  induction G with
  | nil => exact .refl _
  | cons e g ih =>
    obtain ⟨x,y⟩ := e
    simp only [List.map_cons,pick,ends]
    split
    · exact (ih.cons y).cons_cons x
    · exact (ih.cons_cons y).cons x

theorem subset_bound {l : List V} (n : l.Nodup) (s : l ⊆ B) :
    l.length ≤ B.length := by
  induction l generalizing B with
  | nil => simp
  | cons x l ih =>
    obtain ⟨nx,nl⟩ := List.nodup_cons.mp n
    have m : x ∈ B := s (by simp)
    have k := ih nl (B := B.erase x) (by
      intro y hy
      have ne : y ≠ x := by rintro rfl; exact nx hy
      exact (List.mem_erase_of_ne ne).mpr (s (by simp [hy])))
    rw [List.length_erase_of_mem m] at k
    have pos := List.length_pos_of_mem m
    simp only [List.length_cons]
    omega

theorem defect_le (n : (ends G).Nodup) : defect B G ≤ B.length := by
  unfold defect
  rw [← List.length_map (f := pick B)]
  apply subset_bound (n.sublist ((pick_sub B _).trans (ends_sub (List.filter_sublist))))
  intro x hx
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
  have h := (List.mem_filter.mp he).2
  unfold pick
  split
  · assumption
  · rename_i hn
    simpa [single,hn] using h

inductive Steps (G : Pairs V) : List V → List V → Nat → Prop where
  | stop (B : List V) : Steps G B B 0
  | next {B N B' N' D E U W J T H L Z C : List V} {k : Nat}
      (s : Labels B N B' N' D E U W J T H L Z)
      (p : AP1 B (L++Z) G) (rest : Steps G B' C k) : Steps G B C (k+1)

theorem telescope {k : Nat} (t : Steps G B C k) :
    defect B G = defect C G + 2*k := by
  induction t with
  | stop => simp
  | next s p _ ih => rw [decrease s p, ih]; omega

theorem rounds_le {k : Nat} (n : (ends G).Nodup) (t : Steps G B C k) :
    k ≤ B.length / 2 := by
  have := defect_le (B := B) n
  have := telescope t
  omega

#print axioms toggle
#print axioms toggle_pair
#print axioms account
#print axioms decrease
#print axioms pick_sub
#print axioms subset_bound
#print axioms defect_le
#print axioms telescope
#print axioms rounds_le
end ParityDefect
