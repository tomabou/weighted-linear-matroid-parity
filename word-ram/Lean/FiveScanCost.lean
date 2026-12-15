import FiveScan

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Amortization with k positive periods per endpoint. The relation Rel
is a statement about movement of surviving endpoints. It does not
mention failed reads or constrain how the matrix changes.
-/
namespace FiveScanCost
open Lean.Grind ParityGuard FiveScan
variable {V K P F : Type}

structure Entry (V K P F : Type) where
  task : Task V K P F
  tag : V → Nat

structure Fits (pool : List V) (k : Nat) (a : Entry V K P F) : Prop where
  nd : a.task.xs.Nodup
  sub : a.task.xs ⊆ pool
  small : ∀ x ∈ a.task.xs, a.task.g.role x = .plus → a.tag x < k

def Active (a : Task V K P F) (x y : V) :=
  x ∈ a.xs ∧ y ∈ a.xs ∧ a.g.role x = .plus ∧
    (a.g.role y = .plus ∨ a.g.role y = .idle)

variable [IntModule P] [LE P] [DecidableLE P] [DecidableEq K] [Field F] [DecidableEq F]

def Rel (a b : Entry V K P F) :=
  ∀ x y, Active a.task x y → Active b.task x y → a.tag x = b.tag x →
    ∃ δ, (run a.task).time = some (δ+δ) ∧
      b.task.g.h x + b.task.g.h y ≤
        (advance a.task.g δ).h x + (advance a.task.g δ).h y

def Trace (pool : List V) (k : Nat) (ts : List (Task V K P F)) :=
  ∃ rows : List (Entry V K P F), rows.map Entry.task = ts ∧
    (∀ a ∈ rows, Fits pool k a) ∧ rows.Pairwise Rel

def total (ts : List (Task V K P F)) := (ts.map (fun a => reads a)).sum

def bills (a : Entry V K P F) :=
  (run a.task).misses.map fun e => ((a.tag e.1,e.1),e.2)

def stamps (rows : List (Entry V K P F)) := rows.flatMap bills

def poolOf (pool : List V) (k : Nat) := grid (grid (List.range k) pool) pool

omit [IntModule P] [LE P] [DecidableLE P] [DecidableEq K] [Field F] [DecidableEq F] in
theorem capacity {W : Type} {xs ys : List W} (nd : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have mem := sub List.mem_cons_self
    have lt := ih (ys := ys.erase x) tail (by
      intro y hy
      have ne : y ≠ x := fun e => fresh (e ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hy)))
    rw [List.length_erase_of_mem mem] at lt
    have := List.length_pos_of_mem mem
    rw [List.length_cons]
    omega

theorem cost (rows : List (Entry V K P F)) :
    total (rows.map Entry.task) ≤ (stamps rows).length + rows.length := by
  induction rows with
  | nil => simp [total,stamps]
  | cons a rows ih =>
    have h : (run a.task).winner.toList.length ≤ 1 := by cases (run a.task).winner <;> simp
    change _ ≤ (bills a ++ stamps rows).length + _
    rw [List.length_append,bills,List.length_map,List.length_cons]
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    rw [reads]
    omega

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {pool : List V} {k : Nat} {a b : Entry V K P F} {rows : List (Entry V K P F)}

theorem stamped (ha : Fits pool k a) {z : (Nat × V) × V} (m : z ∈ bills a) :
    z ∈ poolOf pool k ∧ Active a.task z.1.2 z.2 ∧ a.tag z.1.2 = z.1.1 ∧
    0 < a.task.g.h z.1.2 + a.task.g.h z.2 ∧ (z.1.2,z.2) ∈ (run a.task).misses := by
  obtain ⟨⟨x,y⟩,mem,rfl⟩ := List.mem_map.mp m
  have l := ((skipped a.task ha.nd).2 _ mem).1
  refine ⟨?_,⟨l.left,l.right,l.plus,l.other⟩,rfl,l.positive,mem⟩
  exact inside.mpr ⟨inside.mpr ⟨List.mem_range.mpr (ha.small x l.left l.plus),ha.sub l.left⟩,
    ha.sub l.right⟩

theorem disjoint (ha : Fits pool k a) (hb : Fits pool k b) (r : Rel a b)
    {z : (Nat × V) × V} (za : z ∈ bills a) (zb : z ∈ bills b) : False := by
  obtain ⟨_,aa,ta,_,ma⟩ := stamped ha za
  obtain ⟨_,ab,tb,positive,_⟩ := stamped hb zb
  obtain ⟨δ,h,le⟩ := r _ _ aa ab (ta.trans tb.symm)
  have nonpos := spent a.task ha.nd ma h
  dsimp only at nonpos
  grind

theorem once (fits : ∀ a ∈ rows, Fits pool k a) (rel : rows.Pairwise Rel) :
    (stamps rows).Nodup := by
  induction rows with
  | nil => exact .nil
  | cons a rows ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp rel
    have ha := fits a List.mem_cons_self
    have tail : ∀ b ∈ rows, Fits pool k b := fun b m => fits b (List.mem_cons_of_mem _ m)
    refine List.nodup_append.mpr ⟨?_,ih tail rest,?_⟩
    · apply List.Pairwise.map _ _ (skipped a.task ha.nd).1
      intro e f ne he
      exact ne (congrArg (fun z : (Nat × V) × V => (z.1.2,z.2)) he)
    · intro z m w n eq
      subst w
      obtain ⟨b,mb,nb⟩ := List.mem_flatMap.mp n
      exact disjoint ha (tail b mb) (first b mb) m nb

theorem bound {ts : List (Task V K P F)} (h : Trace pool k ts) :
    total ts ≤ k * pool.length * pool.length + ts.length := by
  obtain ⟨rows,rfl,fits,rel⟩ := h
  have sub : stamps rows ⊆ poolOf pool k := by
    intro z m
    obtain ⟨a,ma,za⟩ := List.mem_flatMap.mp m
    exact (stamped (fits a ma) za).1
  have hle := capacity (once fits rel) sub
  rw [poolOf,extent,extent,List.length_range] at hle
  exact Nat.le_trans (cost rows) (by rw [List.length_map]; exact Nat.add_le_add_right hle _)

#print axioms capacity
#print axioms cost
#print axioms stamped
#print axioms disjoint
#print axioms once
#print axioms bound
end FiveScanCost
