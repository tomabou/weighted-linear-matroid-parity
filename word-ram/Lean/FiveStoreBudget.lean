import FiveStore

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Width-triggered and explicit materializations, §§6.2–6.3.
The second component of each successful result counts both kinds of
materializations. A Graft consumes no width, including a repeated one. -/
namespace FiveStoreBudget
open Lean.Grind FiveStore

variable {F : Type}

def credit : Op F → Nat
  | .rank _ _ | .retireRow _ | .retireCol _ => 1
  | _ => 0

def force : Op F → Nat
  | .reset => 1
  | _ => 0

def adds (ops : List (Op F)) := (ops.map credit).sum
def forced (ops : List (Op F)) := (ops.map force).sum

theorem counts (ops : List (Op F)) : adds ops + forced ops ≤ ops.length := by
  induction ops with
  | nil => simp [adds,forced]
  | cons o ops ih =>
    have h : credit o + force o ≤ 1 := by cases o <;> simp [credit,force]
    unfold adds forced at *
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,List.length_cons]
    omega

variable [Field F] {s t : Store F} {b k : Nat} {A : Mat F} {o : Op F} {ops : List (Op F)}

def rotate (b : Nat) (s : Store F) : Store F × Nat :=
  if 0 < b ∧ b ≤ width s then (reset s,1) else (s,0)

theorem rotate_exact (b : Nat) (s : Store F) : eval (rotate b s).1 = eval s := by
  unfold rotate
  split
  · exact reset_exact _
  · rfl

theorem rotate_budget (b : Nat) (s : Store F) :
    (rotate b s).2*b + width (rotate b s).1 ≤ width s := by
  unfold rotate
  split
  · rename_i h
    change 1*b + 0 ≤ _
    simpa only [Nat.one_mul,Nat.add_zero] using h.2
  · simp

theorem rotate_width (s : Store F) (pos : 0 < b) : width (rotate b s).1 < b := by
  unfold rotate
  split
  · exact pos
  · rename_i h
    exact Nat.lt_of_not_ge (fun le => h ⟨pos,le⟩)

variable [DecidableEq F]

/-- This is the width *before* any automatic materialization. -/
theorem step_budget (h : step s o = some t) : width t ≤ width s + credit o := by
  cases o with
  | row d r H =>
    rw [step] at h
    split at h
    · cases h
      simp [width,rows,credit]
    · contradiction
  | col d r H =>
    rw [step] at h
    split at h
    · cases h
      simp [width,cols,credit]
    · contradiction
  | rank u v | retireRow _ | retireCol _ =>
    rw [step] at h
    cases h
    exact Nat.le_refl _
  | reset =>
    rw [step] at h
    cases h
    exact Nat.zero_le _

theorem peak (h : step s o = some t) (small : width s < b) : width t ≤ b := by
  have := step_budget h
  have : credit o ≤ 1 := by cases o <;> simp [credit]
  omega

def tick (b : Nat) (s : Store F) (o : Op F) : Option (Store F × Nat) :=
  (step s o).map fun t =>
    let z := rotate b t
    (z.1,z.2 + force o)

def run (b : Nat) (s : Store F) : List (Op F) → Option (Store F × Nat)
  | [] => some (s,0)
  | o::ops => (tick b s o).bind fun z =>
    (run b z.1 ops).map fun w => (w.1,z.2 + w.2)

theorem tick_spec (h : tick b s o = some (t,k)) :
    eval t = dense (eval s) o ∧ k*b + width t ≤ width s + credit o + force o*b ∧
    (0 < b → width t < b) := by
  unfold tick at h
  cases e : step s o with
  | none => rw [e] at h; contradiction
  | some z =>
    rw [e,Option.map_some] at h
    cases h
    refine ⟨(rotate_exact b z).trans (step_exact e),?_,rotate_width z⟩
    have := step_budget e
    have := rotate_budget b z
    rw [Nat.add_mul]
    omega

theorem run_spec (h : run b s ops = some (t,k)) :
    eval t = ops.foldl dense (eval s) ∧ k*b + width t ≤ width s + adds ops + forced ops*b ∧
    (width s < b → width t < b) := by
  induction ops generalizing s k with
  | nil =>
    rw [run] at h
    cases h
    simp [adds,forced]
  | cons o ops ih =>
    rw [run] at h
    cases e : tick b s o with
    | none => rw [e] at h; contradiction
    | some z =>
      obtain ⟨s',c⟩ := z
      rw [e,Option.bind_some] at h
      cases g : run b s' ops with
      | none => rw [g] at h; contradiction
      | some w =>
        obtain ⟨t',k'⟩ := w
        rw [g,Option.map_some] at h
        cases h
        obtain ⟨eq,le,lt⟩ := tick_spec e
        obtain ⟨eq',le',lt'⟩ := ih g
        refine ⟨by rw [List.foldl_cons,←eq,eq'],?_,fun small => lt' (lt (by omega))⟩
        have c₁ : adds (o::ops) = credit o + adds ops := by simp [adds]
        have c₂ : forced (o::ops) = force o + forced ops := by simp [forced]
        rw [c₁,c₂,Nat.add_mul,Nat.add_mul]
        dsimp only at le' ⊢
        omega

theorem exact_run (h : run b s ops = some (t,k)) : eval t = ops.foldl dense (eval s) :=
  (run_spec h).1

theorem budget (h : run b s ops = some (t,k)) :
    k*b + width t ≤ width s + adds ops + forced ops*b :=
  (run_spec h).2.1

theorem width_bound (h : run b s ops = some (t,k)) (small : width s < b) : width t < b :=
  (run_spec h).2.2 small

theorem initial_bound (h : run b (initial A) ops = some (t,k)) :
    k*b ≤ adds ops + forced ops*b := by
  have g := budget h
  have : width (initial A) = 0 := rfl
  omega

theorem no_forced (h : run b (initial A) ops = some (t,k)) (none : forced ops = 0) :
    k*b ≤ adds ops ∧ k*b ≤ ops.length := by
  have g := initial_bound h
  rw [none,Nat.zero_mul,Nat.add_zero] at g
  have := counts ops
  omega


#print axioms counts
#print axioms rotate_exact
#print axioms rotate_budget
#print axioms rotate_width
#print axioms step_budget
#print axioms peak
#print axioms tick_spec
#print axioms run_spec
#print axioms exact_run
#print axioms budget
#print axioms width_bound
#print axioms initial_bound
#print axioms no_forced
end FiveStoreBudget
