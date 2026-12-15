import ParityBare

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Every disjoint family on a finite axis admits private names for replacement
gates. The extended cuts agree on the original axis, even for unused keys.
Only the new row of each gate belongs to its cut. Both new labels are
outside every other cut. The construction takes no upper bound on the keys.
-/
namespace FreshGate
open ParityConnectGate ParityPeelPass

def limit : List Nat → Nat
  | [] => 0
  | x :: xs => max x (limit xs)

def fresh (A : List Nat) (k : Nat) := limit A + 1 + 2 * k

def ext (A : List Nat) (S : Nat → Nat → Bool) (k i : Nat) :=
  if i ∈ A then S k i else decide (i = fresh A k)

def Disjoint (A : List Nat) (S : Nat → Nat → Bool) (cs : List Nat) :=
  ∀ i ∈ cs, ∀ j ∈ cs, ∀ x ∈ A, S i x = true → S j x = true → i = j

variable {A cs ks : List Nat} {S : Nat → Nat → Bool} {i j x : Nat}

theorem small (m : i ∈ A) : i ≤ limit A := by
  induction A with
  | nil => simp at m
  | cons a as ih =>
    rw [limit]
    rcases List.mem_cons.mp m with rfl|h
    · omega
    · have := ih h
      omega

theorem bound {b : Nat} (h : ∀ i ∈ A, i ≤ b) : limit A ≤ b := by
  induction A with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    rw [limit]
    exact Nat.max_le.mpr ⟨h _ List.mem_cons_self,ih (fun i hi => h i (List.mem_cons_of_mem _ hi))⟩

theorem offRow (A : List Nat) (k : Nat) : fresh A k ∉ A := by
  intro m
  have := small m
  unfold fresh at this
  omega

theorem offCol (A : List Nat) (k : Nat) : fresh A k + 1 ∉ A := by
  intro m
  have := small m
  unfold fresh at this
  omega

theorem onAxis (S : Nat → Nat → Bool) (k : Nat) (hi : i ∈ A) :
    ext A S k i = S k i := if_pos hi

def door (A : List Nat) (S : Nat → Nat → Bool) (k : Nat) : Gate Nat :=
  ⟨fresh A k, fresh A k + 1, true, ext A S k,
    by simp [ext, offRow], by simp [ext, offCol]⟩

theorem disjoint (h : Disjoint A S cs) (mi : i ∈ cs) (mj : j ∈ cs)
    (si : ext A S i x = true) (sj : ext A S j x = true) : i = j := by
  by_cases hx : x ∈ A
  · rw [onAxis _ _ hx] at si sj
    exact h i mi j mj x hx si sj
  simp only [ext,if_neg hx ] at si sj
  have a := _root_.of_decide_eq_true si
  have b := _root_.of_decide_eq_true sj
  unfold fresh at a b
  omega

theorem lam (h : Disjoint A S cs) : Laminar (ext A S) cs := by
  intro i mi j mj
  by_cases same : i = j
  · subst j
    exact .inl (fun _ e => e)
  exact .inr (.inr (fun _ si => Bool.eq_false_iff.mpr
    (fun sj => same (disjoint h mi mj si sj))))

theorem ports (A : List Nat) (S : Nat → Nat → Bool) (hi : i ∈ cs) :
    Ports (ext A S) cs (door A S) i := by
  refine ⟨hi,fun _ => Iff.rfl,?_⟩
  intro k _ ne
  simp only [door,ext,offRow,offCol,ite_false]
  apply decide_eq_decide.mpr
  unfold fresh
  omega

theorem newOrder (A : List Nat) (S : Nat → Nat → Bool) (h : ks.Nodup) :
    ks.Pairwise (fun i j => ¬Below (ext A S) j i) := by
  apply List.Pairwise.imp _ h
  intro i j ne below
  have e := below (fresh A j) (door A S j).mr
  simp only [ext,if_neg (offRow A j),decide_eq_true_eq] at e
  unfold fresh at e
  omega

theorem nd (S : Nat → Nat → Bool) (a : A.Nodup) (h : ks.Nodup) :
    (A ++ (((ks.map (door A S)).map Gate.col) ++ ((ks.map (door A S)).map Gate.row))).Nodup := by
  have left : ((ks.map (door A S)).map Gate.col).Nodup := by
    rw [List.map_map,List.Nodup,List.pairwise_map]
    exact h.imp (fun {x y} ne => by simp [door,fresh]; omega)
  have right : ((ks.map (door A S)).map Gate.row).Nodup := by
    rw [List.map_map,List.Nodup,List.pairwise_map]
    exact h.imp (fun {x y} ne => by simp [door,fresh]; omega)
  rw [List.nodup_append,List.nodup_append]
  refine ⟨a,⟨left,right,?_⟩,?_⟩
  · simp only [List.map_map,List.mem_map,Function.comp_apply,door,fresh]
    grind
  · intro i mi j mj eq
    subst i
    simp only [List.mem_append,List.map_map,List.mem_map,Function.comp_apply,door] at mj
    rcases mj with ⟨k,_,rfl⟩|⟨k,_,rfl⟩
    · exact offCol A k mi
    · exact offRow A k mi

#print axioms small
#print axioms bound
#print axioms offRow
#print axioms offCol
#print axioms onAxis
#print axioms disjoint
#print axioms lam
#print axioms ports
#print axioms newOrder
#print axioms nd
end FreshGate
