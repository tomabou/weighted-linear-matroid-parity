import ParityAcyclic
import ParityPeel

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Step 1 as simultaneous row and column copies. A cut is oriented
towards the old matched row. The new column is on that side, the new
row on the other side. No fixed order of insertion is needed.
-/
namespace ParityCopies
open Lean.Grind ParityBR ParityRank ParityBridge ParityNonzero ParityAcyclic
variable {V F : Type} [Field F] {M : V → V → F} {R C T J : List V} {m : V → V}

def leSide (U : V → V → Bool) (j k : V) :=
  ∀ i, U j i = true → U k i = true

/-- Each new column j names the new row row j and the selected original
edge (src j, m (src j)). The two alternatives for entries between copies
are the two possible orders of creation. -/
structure Copies (M : V → V → F) (R C T : List V) (m : V → V) where
  row : V → V
  src : V → V
  U : V → V → Bool
  start : ∀ j ∈ T, src j ∈ R
  crosses : ∀ j ∈ T, U j (src j) = true ∧ U j (m (src j)) = false
  newPair : ∀ j ∈ T, U j j = true ∧ U j (row j) = false
  together : ∀ j ∈ T, ∀ k ∈ T, j ≠ k → U k j = U k (row j)
  comparable : ∀ j ∈ T, ∀ k ∈ T, src j = src k → leSide U j k ∨ leSide U k j
  colCopy : ∀ i ∈ R, ∀ j ∈ T, M i j = if U j i then M i (m (src j)) else 0
  rowCopy : ∀ j ∈ T, ∀ i ∈ C, M (row j) i = if U j i then 0 else M (src j) i
  zero : ∀ j ∈ T, M (row j) j = 0
  later : ∀ j ∈ T, ∀ k ∈ T, j ≠ k →
    (M (row j) k = if U k (row j) then M (row j) (m (src k)) else 0) ∨
    (M (row j) k = if U j k then 0 else M (src j) k)

variable (c : Copies M R C T m)

def restrict (S : List V) (h : S ⊆ T) : Copies M R C S m where
  row := c.row
  src := c.src
  U := c.U
  start := fun i hi => c.start i (h hi)
  crosses := fun i hi => c.crosses i (h hi)
  newPair := fun i hi => c.newPair i (h hi)
  together := fun i hi j hj => c.together i (h hi) j (h hj)
  comparable := fun i hi j hj => c.comparable i (h hi) j (h hj)
  colCopy := fun i hi j hj => c.colCopy i hi j (h hj)
  rowCopy := fun i hi => c.rowCopy i (h hi)
  zero := fun i hi => c.zero i (h hi)
  later := fun i hi j hj => c.later i (h hi) j (h hj)

theorem original (j : V) (hj : j ∈ T) : M (c.src j) j = M (c.src j) (m (c.src j)) := by
  rw [c.colCopy _ (c.start j hj) j hj,if_pos (c.crosses j hj).1]

theorem marker (j k : V) (hj : j ∈ T) (hk : k ∈ T) (n : j ≠ k)
    (le : leSide c.U j k) : c.U k (c.row j) = true ∧ c.U j k = false := by
  have a := le j (c.newPair j hj).1
  have b : c.U j (c.row k) = false := by
    cases eq : c.U j (c.row k)
    · rfl
    · have := le _ eq
      rw [(c.newPair k hk).2] at this
      contradiction
  rw [←c.together j hj k hk n,c.together k hk j hj (Ne.symm n)]
  exact ⟨a,b⟩

theorem earlier (p : Pair M R C m) (j k : V) (hj : j ∈ T) (hk : k ∈ T)
    (n : j ≠ k) (eq : c.src j = c.src k) (le : leSide c.U j k) :
    M (c.row j) k = M (c.src j) k := by
  obtain ⟨r,l⟩ := marker c j k hj hk n le
  rcases c.later j hj k hk n with h|h
  · rw [h,if_pos r,c.rowCopy j hj _ (p.row _ (c.start k hk)).1,
      c.colCopy _ (c.start j hj) k hk,←eq,(c.crosses j hj).2]
    have a := (c.crosses k hk).1
    rw [←eq] at a
    simp [a]
  · rw [h,l]; rfl

theorem later_zero (j k : V) (hj : j ∈ T) (hk : k ∈ T)
    (n : j ≠ k) (le : leSide c.U k j) : M (c.row j) k = 0 := by
  obtain ⟨_,_⟩ := marker c k j hk hj (Ne.symm n) le
  have a := le _ (c.newPair k hk).1
  have b : c.U k (c.row j) = false := by
    rw [←c.together j hj k hk n]
    exact (marker c k j hk hj (Ne.symm n) le).2
  rcases c.later j hj k hk n with h|h
  · simp [h,b]
  · simp [h,a]

theorem inherited (p : Pair M R C m) (j k : V) (hj : j ∈ T) (hk : k ∈ T)
    (ne : M (c.row j) k ≠ 0) : M (c.src j) (m (c.src k)) ≠ 0 := by
  have n : j ≠ k := fun e => ne (e ▸ c.zero j hj)
  rcases c.later j hj k hk n with h|h
  · rw [h,c.rowCopy j hj _ (p.row _ (c.start k hk)).1] at ne
    intro e; simp [e] at ne
  · rw [h,c.colCopy _ (c.start j hj) k hk] at ne
    intro e; simp [e] at ne

theorem smallest (U : V → V → Bool) (l : List V) (pos : ∃ i, i ∈ l)
    (cmp : ∀ j ∈ l, ∀ k ∈ l, leSide U j k ∨ leSide U k j) :
    ∃ j ∈ l, ∀ k ∈ l, leSide U j k := by
  induction l with
  | nil => simp at pos
  | cons i l ih =>
    by_cases hi : ∃ k, k ∈ l
    · have inc := fun z (h : z ∈ l) => List.mem_cons_of_mem i h
      obtain ⟨j,hj,le⟩ := ih hi (fun a ha b hb => cmp a (inc a ha) b (inc b hb))
      rcases cmp i List.mem_cons_self j (inc _ hj) with h|h
      · refine ⟨i,List.mem_cons_self,?_⟩
        intro k hk z hz
        rcases List.mem_cons.mp hk with rfl|hk
        · exact hz
        · exact le k hk z (h z hz)
      · refine ⟨j,inc _ hj,?_⟩
        intro k hk
        rcases List.mem_cons.mp hk with rfl|hk
        · exact h
        · exact le k hk
    · refine ⟨i,List.mem_cons_self,?_⟩
      intro k hk z hz
      rw [(List.mem_cons.mp hk).resolve_right (fun h => hi ⟨_,h⟩)]
      exact hz

variable [DecidableEq V]

theorem isolate (l : List V) (d : l.Nodup) (j : V) (hj : j ∈ l)
    (f g : V → F) (h : lin l f = lin l g)
    (diff : ∀ k ∈ l, j ≠ k → f k = g k) : f j = g j := by
  have p := List.perm_cons_erase hj
  have tail : lin (l.erase j) f = lin (l.erase j) g := by
    apply congr_lin
    intro k hk
    exact diff k (List.mem_of_mem_erase hk) (Ne.symm (d.mem_erase_iff.mp hk).1)
  rw [lin_perm f p,lin_perm g p,cons_lin,cons_lin,tail] at h
  grind

#print axioms original
#print axioms marker
#print axioms earlier
#print axioms later_zero
#print axioms inherited
#print axioms smallest
#print axioms isolate
end ParityCopies
