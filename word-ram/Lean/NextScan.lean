import ParityImmRun

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
After a price update, query the unique sender of opposite height for each
idle endpoint and each sending column. A strong pair is queried only from
the column side. All row/column choices are made before reading the matrix.
-/
namespace NextScan
open Lean.Grind ParityGuard

variable {Q F : Type} [IntModule Q] [DecidableEq Q]

def probe (b : Frame Nat Nat Q) (xs : List Nat) (x : Nat) : Option (Nat × Nat) :=
  match (byList b [] xs).sender (-b.h x) with
  | none => none
  | some y =>
    if (b.role x = .idle ∨ (b.role x = .plus ∧ b.pos x = false)) ∧
        b.block x ≠ b.block y ∧ b.pos x ≠ b.pos y then
      if b.pos x then some (x,y) else some (y,x)
    else none

def targets (b : Frame Nat Nat Q) (xs : List Nat) := xs.filterMap (probe b xs)

def fav (b : Frame Nat Nat Q) (e : Nat × Nat) :=
  decide (b.role e.1 = .plus ∧ b.role e.2 = .plus)

def queue (b : Frame Nat Nat Q) (xs : List Nat) :=
  let ps := targets b xs
  ps.filter (fav b) ++ ps.filter (fun e => !fav b e)

theorem ordered (b : Frame Nat Nat Q) (xs : List Nat) :
    (queue b xs).Perm (targets b xs) :=
  List.filter_append_perm (fav b) (targets b xs)

theorem slots (b : Frame Nat Nat Q) (xs : List Nat) :
    (queue b xs).length ≤ xs.length := by
  rw [(ordered b xs).length_eq]
  exact List.length_filterMap_le _ _

variable {b : Frame Nat Nat Q} {xs : List Nat} {i j : Nat}

theorem sound (h : (i,j) ∈ targets b xs) :
    Outside b i j ∧ Converging b i j ∧ b.h i + b.h j = 0 ∧
    b.pos i = true ∧ b.pos j = false ∧ i ∈ xs ∧ j ∈ xs := by
  obtain ⟨x,m,e⟩ := List.mem_filterMap.mp h
  unfold probe at e
  cases sy : (byList b [] xs).sender (-b.h x) with
  | none => simp [sy] at e
  | some y =>
    have my : y ∈ xs := List.mem_of_find?_eq_some sy
    have cmp := List.find?_some sy
    have ⟨py,hy⟩ : b.role y = .plus ∧ b.h y = -b.h x :=
      _root_.of_decide_eq_true cmp
    rw [sy] at e
    dsimp only at e
    split at e
    · rename_i good
      split at e
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
        unfold Outside Converging
        grind
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
        unfold Outside Converging
        grind
    · contradiction

theorem included (unique : Unique b)
    (mi : i ∈ xs) (mj : j ∈ xs) (pi : b.pos i = true) (pj : b.pos j = false)
    (o : Outside b i j) (c : Converging b i j) (z : b.h i + b.h j = 0) :
    (i,j) ∈ targets b xs := by
  have send := (covered unique [] xs (by simp)).2
  have ne := show b.block i ≠ b.block j from o
  apply List.mem_filterMap.mpr
  by_cases hi : b.role i = .plus
  · have r : b.role j = .idle ∨ b.role j = .plus := by unfold Converging at c; grind
    have e : (byList b [] xs).sender (-b.h j) = some i := by
      rw [show -b.h j = b.h i by grind]
      exact send i mi hi
    refine ⟨j,mj,?_⟩
    simp [probe,e,pi,pj,Ne.symm ne,r]
  · have r : b.role i = .idle ∧ b.role j = .plus := by unfold Converging at c; grind
    have e : (byList b [] xs).sender (-b.h i) = some j := by
      rw [show -b.h i = b.h j by grind]
      exact send j mj r.2
    refine ⟨i,mi,?_⟩
    simp [probe,e,pi,pj,ne,r.1]

theorem origin {x : Nat} {e : Nat × Nat} (h : probe b xs x = some e) :
    (if b.role e.1 = .idle then e.1 else e.2) = x := by
  unfold probe at h
  cases sy : (byList b [] xs).sender (-b.h x) with
  | none => simp [sy] at h
  | some y =>
    have cmp := List.find?_some sy
    have ⟨py,_⟩ : b.role y = .plus ∧ b.h y = -b.h x := _root_.of_decide_eq_true cmp
    rw [sy] at h
    dsimp only at h
    split at h
    · rename_i good
      split at h <;> rw [← Option.some.inj h] <;> dsimp only <;> grind
    · contradiction

theorem distinct (b : Frame Nat Nat Q) (xs : List Nat) (nd : xs.Nodup) :
    (queue b xs).Nodup := by
  apply (ordered b xs).nodup_iff.mpr
  apply List.Pairwise.filterMap _ _ nd
  rintro x y ne u m v n eq
  subst v
  exact ne ((origin m).symm.trans (origin n))

variable [Field F] [DecidableEq F] {M : Nat → Nat → F}

def read (M : Nat → Nat → F) (e : Nat × Nat) := decide (M e.1 e.2 ≠ 0)

def run (b : Frame Nat Nat Q) (M : Nat → Nat → F) (xs : List Nat) : Option (Nat × Nat) :=
  (queue b xs).find? (read M)

theorem preferred (h : run b M xs = some (i,j))
    {s t : Nat} (m : (s,t) ∈ targets b xs) (p : Strong b s t) (nz : M s t ≠ 0) :
    Strong b i j := by
  have mp : (s,t) ∈ (targets b xs).filter (fav b) :=
    List.mem_filter.mpr ⟨m,decide_eq_true p.2⟩
  unfold run queue at h
  rw [List.find?_append] at h
  cases e : ((targets b xs).filter (fav b)).find? (read M) with
  | none => exact False.elim (List.find?_eq_none.mp e _ mp (decide_eq_true nz))
  | some q =>
    rw [e] at h
    have eq : q = (i,j) := Option.some.inj h
    subst q
    have hm := List.mem_filter.mp (List.mem_of_find?_eq_some e)
    exact ⟨(sound hm.1).1,of_decide_eq_true hm.2⟩

theorem success
    (live : ∀ i j, M i j ≠ 0 → i ∈ xs ∧ j ∈ xs ∧ b.pos i = true ∧ b.pos j = false)
    (unique : ∀ i j, b.role i = .plus → b.role j = .plus → b.h i = b.h j → i=j)
    (opens : ¬ Closed b M) :
    ∃ i j, run b M xs = some (i,j) ∧ M i j ≠ 0 ∧ Outside b i j ∧ Converging b i j ∧
      b.h i + b.h j = 0 ∧
      ((∃ s t, Strong b s t ∧ M s t ≠ 0 ∧ b.h s + b.h t = 0) → Strong b i j) := by
  cases h : run b M xs with
  | none =>
    apply False.elim
    apply opens
    intro i j o c z
    apply Classical.byContradiction
    intro nz
    obtain ⟨mi,mj,pi,pj⟩ := live i j nz
    have m := (ordered b xs).mem_iff.mpr (included unique mi mj pi pj o c z)
    exact List.find?_eq_none.mp h _ m (decide_eq_true nz)
  | some q =>
    obtain ⟨i,j⟩ := q
    have m := (ordered b xs).mem_iff.mp (List.mem_of_find?_eq_some h)
    obtain ⟨o,c,z,_⟩ := sound m
    have cmp := List.find?_some h
    refine ⟨i,j,rfl,_root_.of_decide_eq_true cmp,o,c,z,?_⟩
    rintro ⟨s,t,p,nz,ht⟩
    obtain ⟨ms,mt,ps,pt⟩ := live s t nz
    exact preferred h (included unique ms mt ps pt p.1 (.inl p.2) ht) p nz

#print axioms ordered
#print axioms slots
#print axioms sound
#print axioms included
#print axioms origin
#print axioms distinct
#print axioms preferred
#print axioms success
end NextScan
