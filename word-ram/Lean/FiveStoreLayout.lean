import FiveStoreBudget

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
An independent sufficient condition for the sparse guards. A claim
records a bud and its targets. Claims with different buds on the same
axis stay disjoint until retirement. Repeated changes for one bud need
no further separation. Automatic resets may delete more slots than this
bookkeeping predicts. No hypothesis refers to a computed store.
-/
namespace FiveStoreLayout
open Lean.Grind FiveStore FiveStoreBudget

variable {F : Type}

abbrev Claims := List (Nat × List Nat)

structure Book where
  left : Claims
  right : Claims

def empty : Book := ⟨[],[]⟩

def removeBud (cs : Claims) (d : Nat) := cs.filter fun z => decide (z.1 ≠ d)

/-- Active claims since the last explicit reset. -/
def record (q : Book) : Op F → Book
  | .row d _ H => {q with left := (d,H) :: q.left}
  | .col d _ H => {q with right := (d,H) :: q.right}
  | .rank _ _ => q
  | .retireRow d => {q with left := removeBud q.left d}
  | .retireCol d => {q with right := removeBud q.right d}
  | .reset => empty

def Disjoint (cs : Claims) (d : Nat) (H : List Nat) : Prop :=
  d ∉ H ∧ ∀ z ∈ cs, z.1 = d ∨ ∀ i ∈ d::H, i ∉ z.1::z.2

def Allowed (q : Book) : Op F → Prop
  | .row d _ H => Disjoint q.left d H
  | .col d _ H => Disjoint q.right d H
  | _ => True

def Separate (q : Book) : List (Op F) → Prop
  | [] => True
  | o::ops => Allowed q o ∧ Separate (record q o) ops

def Covers (cs : Claims) (m : Sparse F) : Prop :=
  ∀ i e c, m i = some (e,c) → i ≠ e ∧ ∃ H, (e,H) ∈ cs ∧ i ∈ H

def Fits (q : Book) (s : Store F) := Covers q.left s.left ∧ Covers q.right s.right

variable {cs : Claims} {q : Book} {s : Store F} {m : Sparse F} {d : Nat} {H : List Nat}

theorem start (q : Book) (A : Mat F) : Fits q (initial A) := by
  simp [Fits,Covers,initial]

theorem safe (old : Covers cs m) (sep : Disjoint cs d H) : Safe m d H := by
  have unique (i e : Nat) (c : F) (hi : i ∈ d::H) (f : m i = some (e,c)) :
      i ≠ e ∧ e = d := by
    obtain ⟨ne,J,hj,mem⟩ := old i e c f
    exact ⟨ne, (sep.2 (e,J) hj).resolve_right
      (fun dis => dis i hi (List.mem_cons_of_mem _ mem))⟩
  refine ⟨?_,sep.1,?_⟩
  · cases h : m d with
    | none => rfl
    | some z =>
      obtain ⟨e,c⟩ := z
      obtain ⟨ne,eq⟩ := unique d e c List.mem_cons_self h
      exact False.elim (ne eq.symm)
  · intro i hi
    cases h : m i with
    | none => rfl
    | some z =>
      obtain ⟨e,c⟩ := z
      exact (unique i e c (List.mem_cons_of_mem _ hi) h).2

theorem drop (old : Covers cs m) (d : Nat) : Covers (removeBud cs d) (clear m d) := by
  intro i e c h
  unfold clear at h
  cases f : m i with
  | none => rw [f] at h; contradiction
  | some z =>
    obtain ⟨a,b⟩ := z
    rw [f] at h
    dsimp only at h
    split at h
    · contradiction
    · rename_i ne
      cases h
      obtain ⟨n,J,hj,mem⟩ := old i _ _ f
      exact ⟨n,J,List.mem_filter.mpr ⟨hj,decide_eq_true ne⟩,mem⟩

variable [Field F] {o : Op F} {ops : List (Op F)} {A : Mat F}

def Pivot (A : Mat F) : Op F → Prop
  | .row d r _ => A d r ≠ 0
  | .col d r _ => A r d ≠ 0
  | _ => True

def Pivots (A : Mat F) : List (Op F) → Prop
  | [] => True
  | o::ops => Pivot A o ∧ Pivots (dense A o) ops

theorem claim (old : Covers cs m) (clean : d ∉ H) (a : Vec F) :
    Covers ((d,H) :: cs) (push m d H a) := by
  intro i e c h
  unfold push at h
  split at h
  · rename_i hi
    cases h
    exact ⟨fun he => clean (he ▸ hi),H,List.mem_cons_self,hi⟩
  · obtain ⟨ne,J,hj,mem⟩ := old i e c h
    exact ⟨ne,J,List.mem_cons_of_mem _ hj,mem⟩

theorem rotate_fits (b : Nat) (h : Fits q s) : Fits q (rotate b s).1 := by
  unfold rotate
  split
  · exact start q (eval s)
  · exact h

variable [DecidableEq F]

theorem enabled (fit : Fits q s) (sep : Allowed q o) (pivot : Pivot (eval s) o) :
    ∃ t, step s o = some t ∧ Fits (record q o) t := by
  cases o with
  | row d r H =>
    change Disjoint q.left d H at sep
    rw [step,if_pos ⟨safe fit.1 sep,pivot⟩]
    exact ⟨_,rfl,claim fit.1 sep.1 _,fit.2⟩
  | col d r H =>
    change Disjoint q.right d H at sep
    rw [step,if_pos ⟨safe fit.2 sep,pivot⟩]
    exact ⟨_,rfl,fit.1,claim fit.2 sep.1 _⟩
  | rank u v => exact ⟨_,rfl,fit⟩
  | retireRow d => exact ⟨_,rfl,drop fit.1 d,fit.2⟩
  | retireCol d => exact ⟨_,rfl,fit.1,drop fit.2 d⟩
  | reset => exact ⟨_,rfl,start empty (eval s)⟩

theorem continue_run (b : Nat) (fit : Fits q s) (layout : Separate q ops)
    (piv : Pivots (eval s) ops) : ∃ t k, FiveStoreBudget.run b s ops = some (t,k) := by
  induction ops generalizing q s with
  | nil => exact ⟨_,_,rfl⟩
  | cons o ops ih =>
    obtain ⟨t,h,fit'⟩ := enabled fit layout.1 piv.1
    have ticked : tick b s o = some ((rotate b t).1,(rotate b t).2 + force o) := by
      rw [tick,h]
      rfl
    have after : Pivots (eval (rotate b t).1) ops := by
      rw [rotate_exact,step_exact h]
      exact piv.2
    obtain ⟨z,k,f⟩ := ih (rotate_fits b fit') layout.2 after
    refine ⟨z,(rotate b t).2 + force o + k,?_⟩
    rw [FiveStoreBudget.run,ticked,Option.bind_some]
    dsimp only
    rw [f]
    rfl

theorem execute (b : Nat) (layout : Separate empty ops) (piv : Pivots A ops) :
    ∃ t k, FiveStoreBudget.run b (initial A) ops = some (t,k) :=
  continue_run b (start empty A) layout (by rw [initial_exact]; exact piv)

theorem certified {b : Nat} (pos : 0 < b) (layout : Separate empty ops) (piv : Pivots A ops) :
    ∃ t k, FiveStoreBudget.run b (initial A) ops = some (t,k) ∧
      eval t = ops.foldl dense A ∧ width t < b ∧ k*b ≤ adds ops + forced ops*b := by
  obtain ⟨t,k,h⟩ := execute b layout piv
  exact ⟨t,k,h,by rw [exact_run h,initial_exact],width_bound h pos,initial_bound h⟩

#print axioms start
#print axioms safe
#print axioms drop
#print axioms claim
#print axioms rotate_fits
#print axioms enabled
#print axioms continue_run
#print axioms execute
#print axioms certified
end FiveStoreLayout
