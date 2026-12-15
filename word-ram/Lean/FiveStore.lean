import Std

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Single-width buffering, §6.2. A slot is one sparse row, with its source and
coefficient. The two sparse actions on the base table are separate from
the low-rank factors. Functions here model indexed arrays extensionally.
The guard for an elementary change reads only the source, target slots
and the pivot. No assumption about the order of changes is used.
-/
namespace FiveStore
open Lean.Grind

abbrev Vec (F : Type) := Nat → F
abbrev Mat (F : Type) := Nat → Nat → F
abbrev Slot (F : Type) := Option (Nat × F)
abbrev Sparse (F : Type) := Nat → Slot F
abbrev Factors (F : Type) := List (Vec F × Vec F)

structure Store (F : Type) where
  base : Mat F
  left : Sparse F
  right : Sparse F
  uv : Factors F

inductive Op (F : Type) where
  | row (d r : Nat) (H : List Nat)
  | col (d r : Nat) (H : List Nat)
  | rank (u v : Vec F)
  | retireRow (d : Nat)
  | retireCol (d : Nat)
  | reset

variable {F : Type}

/-- The entire footprint of one side of the sparsity guard. -/
def permitted (e : Slot F) (d : Nat) := (e.map Prod.fst).getD d = d

def Safe (m : Sparse F) (d : Nat) (H : List Nat) : Prop :=
  m d = none ∧ d ∉ H ∧ ∀ i ∈ H, permitted (m i) d

instance [DecidableEq F] (m : Sparse F) (d : Nat) (H : List Nat) :
    Decidable (Safe m d H) := by
  unfold Safe permitted
  infer_instance

def initial (A : Mat F) : Store F := ⟨A,fun _ => none,fun _ => none,[]⟩
def width (s : Store F) := s.uv.length

variable [Field F]

def act (v : Vec F) (i : Nat) : Slot F → F
  | none => v i
  | some (d,c) => v i + c * v d

def sparse (s : Store F) (i j : Nat) : F :=
  act (fun k => act (s.base k) j (s.right j)) i (s.left i)

def dot (i j : Nat) : Factors F → F
  | [] => 0
  | (u,v)::us => u i * v j + dot i j us

def eval (s : Store F) (i j : Nat) : F := sparse s i j + dot i j s.uv

def reset (s : Store F) := initial (eval s)

def augment (s : Store F) (u v : Vec F) : Store F := { s with uv := (u,v)::s.uv }

/-- Accumulate on a slot owned by the same bud. Zero is also a legal
coefficient and need not be detected to keep the representation sparse. -/
def push (m : Sparse F) (d : Nat) (H : List Nat) (a : Vec F) (i : Nat) : Slot F :=
  if i ∈ H then some (d, ((m i).map Prod.snd).getD 0 + a i)
  else m i

def shift (d : Nat) (a v : Vec F) (i : Nat) := v i + a i * v d

def rows (s : Store F) (d : Nat) (H : List Nat) (a : Vec F) : Store F :=
  { s with left := push s.left d H a, uv := s.uv.map (fun p => (shift d a p.1,p.2)) }

def cols (s : Store F) (d : Nat) (H : List Nat) (a : Vec F) : Store F :=
  { s with right := push s.right d H a, uv := s.uv.map (fun p => (p.1,shift d a p.2)) }

def clear (m : Sparse F) (d i : Nat) : Slot F :=
  match m i with
  | none => none
  | some (e,c) => if e = d then none else some (e,c)

def takeCoeff (m : Sparse F) (d i : Nat) : F :=
  match m i with
  | none => 0
  | some (e,c) => if e = d then c else 0

/-- The opposite sparse side is evaluated against the base table, without
any contribution from the factors already in the buffer. -/
def retireRow (s : Store F) (d : Nat) : Store F :=
  augment {s with left := clear s.left d} (takeCoeff s.left d)
    (fun j => act (s.base d) j (s.right j))

def retireCol (s : Store F) (d : Nat) : Store F :=
  augment {s with right := clear s.right d}
    (fun i => act (fun k => s.base k d) i (s.left i)) (takeCoeff s.right d)

def colCoeff (A : Mat F) (d r : Nat) (H : List Nat) (j : Nat) :=
  if j ∈ H then -(A r j) / A r d else 0

def rowCoeff (A : Mat F) (d r : Nat) (H : List Nat) (i : Nat) :=
  if i ∈ H then -(A i r) / A d r else 0

/-- Dense semantics computes all coefficients from the pre-operation table. -/
def dense (A : Mat F) : Op F → Mat F
  | .row d r H => fun i j => A i j + rowCoeff A d r H i * A d j
  | .col d r H => fun i j => A i j + colCoeff A d r H j * A i d
  | .rank u v => fun i j => A i j + u i * v j
  | .retireRow _ | .retireCol _ | .reset => A

def step [DecidableEq F] (s : Store F) : Op F → Option (Store F)
  | .row d r H =>
    if Safe s.left d H ∧ eval s d r ≠ 0 then
      some (rows s d H (rowCoeff (eval s) d r H))
    else none
  | .col d r H =>
    if Safe s.right d H ∧ eval s r d ≠ 0 then
      some (cols s d H (colCoeff (eval s) d r H))
    else none
  | .rank u v => some (augment s u v)
  | .retireRow d => some (retireRow s d)
  | .retireCol d => some (retireCol s d)
  | .reset => some (reset s)

def run [DecidableEq F] (s : Store F) : List (Op F) → Option (Store F)
  | [] => some s
  | o::ops => (step s o).bind (fun t => run t ops)

theorem initial_exact (A : Mat F) : eval (initial A) = A := by
  funext i j
  change A i j + 0 = A i j
  grind

theorem reset_exact (s : Store F) : eval (reset s) = eval s :=
  initial_exact (eval s)

theorem augment_exact (s : Store F) (u v : Vec F) :
    eval (augment s u v) = dense (eval s) (.rank u v) := by
  funext i j
  change sparse s i j + (u i*v j + dot i j s.uv) = sparse s i j + dot i j s.uv + u i*v j
  grind


/-- The two actions on the base commute, including their mixed term. -/
theorem transpose_act (A : Mat F) (i j : Nat) (l r : Slot F) :
    act (fun k => act (A k) j r) i l =
    act (fun k => act (fun t => A t k) i l) j r := by
  cases l with
  | none => rfl
  | some p =>
    obtain ⟨d,c⟩ := p
    cases r with
    | none => rfl
    | some p =>
      obtain ⟨e,b⟩ := p
      simp only [act]
      grind

/-- Four reads of the base suffice even when both slots are active. -/
theorem four_reads (s : Store F) (i j d e : Nat) (a b : F)
    (l : s.left i = some (d,a)) (r : s.right j = some (e,b)) :
    eval s i j = s.base i j + a * s.base d j + b * s.base i e +
      (a*b)*s.base d e + dot i j s.uv := by
  simp only [eval,sparse,l,r,act]
  grind

theorem act_push (m : Sparse F) (d : Nat) (H : List Nat) (a v : Vec F) (i : Nat)
    (guard : Safe m d H) (support : ∀ k, k ∉ H → a k = 0) :
    act v i (push m d H a i) = act v i (m i) + a i * act v d (m d) := by
  rw [guard.1,act,push]
  by_cases h : i ∈ H
  · rw [if_pos h]
    have p := guard.2.2 i h
    cases e : m i with
    | none =>
      change v i + (0 + a i) * v d = v i + a i * v d
      grind
    | some z =>
      obtain ⟨f,c⟩ := z
      rw [e] at p
      change f = d at p
      subst f
      change v i + (c + a i) * v d = v i + c*v d + a i * v d
      grind
  · rw [if_neg h,support i h]
    grind

theorem dot_rows (uv : Factors F) (d i j : Nat) (a : Vec F) :
    dot i j (uv.map (fun p => (shift d a p.1,p.2))) =
      dot i j uv + a i * dot d j uv := by
  induction uv with
  | nil => simp only [List.map_nil,dot]; grind
  | cons z uv ih =>
    obtain ⟨u,v⟩ := z
    simp only [List.map_cons,dot,ih,shift]
    grind

theorem dot_cols (uv : Factors F) (d i j : Nat) (a : Vec F) :
    dot i j (uv.map (fun p => (p.1,shift d a p.2))) =
      dot i j uv + a j * dot i d uv := by
  induction uv with
  | nil => simp only [List.map_nil,dot]; grind
  | cons z uv ih =>
    obtain ⟨u,v⟩ := z
    simp only [List.map_cons,dot,ih,shift]
    grind

theorem rows_exact (s : Store F) (d : Nat) (H : List Nat) (a : Vec F)
    (guard : Safe s.left d H) (support : ∀ k, k ∉ H → a k = 0) (i j : Nat) :
    eval (rows s d H a) i j = eval s i j + a i * eval s d j := by
  simp only [eval,sparse,rows,dot_rows]
  rw [act_push _ _ _ _ _ _ guard support]
  grind

theorem cols_exact (s : Store F) (d : Nat) (H : List Nat) (a : Vec F)
    (guard : Safe s.right d H) (support : ∀ k, k ∉ H → a k = 0) (i j : Nat) :
    eval (cols s d H a) i j = eval s i j + a j * eval s i d := by
  simp only [eval,sparse,cols,dot_cols]
  rw [transpose_act,transpose_act s.base i j,transpose_act s.base i d]
  rw [act_push _ _ _ _ _ _ guard support]
  grind

theorem act_retire (m : Sparse F) (d : Nat) (v : Vec F) (i : Nat) :
    act v i (clear m d i) + takeCoeff m d i * v d = act v i (m i) := by
  unfold clear takeCoeff
  cases m i with
  | none => simp only [act]; grind
  | some z =>
    obtain ⟨f,c⟩ := z
    by_cases h : f = d
    · subst f
      simp [act]
    · simp only [act,if_neg h]
      grind

theorem retire_row_exact (s : Store F) (d : Nat) : eval (retireRow s d) = eval s := by
  funext i j
  simp only [retireRow,eval,sparse,augment,dot]
  have h := act_retire s.left d (fun k => act (s.base k) j (s.right j)) i
  grind

theorem retire_col_exact (s : Store F) (d : Nat) : eval (retireCol s d) = eval s := by
  funext i j
  simp only [retireCol,eval,sparse,augment,dot]
  rw [transpose_act,transpose_act s.base i j]
  have h := act_retire s.right d (fun k => act (fun t => s.base t k) i (s.left i)) j
  grind

/-- Both orders give the same table. Each retirement clears its own slot
before the next one reads it, so the mixed term occurs only once. -/
theorem retire_both (s : Store F) (d e : Nat) :
    eval (retireCol (retireRow s d) e) = eval s ∧
    eval (retireRow (retireCol s e) d) = eval s := by
  rw [retire_col_exact,retire_row_exact,retire_row_exact,retire_col_exact]
  exact ⟨rfl,rfl⟩

variable [DecidableEq F] {s t : Store F} {o : Op F} {ops : List (Op F)}

theorem step_exact (h : step s o = some t) : eval t = dense (eval s) o := by
  cases o with
  | row d r H =>
    rw [step] at h
    split at h
    · rename_i ok
      cases h
      funext i j
      exact rows_exact s d H _ ok.1 (fun k hk => by simp [rowCoeff,hk]) i j
    · contradiction
  | col d r H =>
    rw [step] at h
    split at h
    · rename_i ok
      cases h
      funext i j
      exact cols_exact s d H _ ok.1 (fun k hk => by simp [colCoeff,hk]) i j
    · contradiction
  | rank u v =>
    rw [step] at h
    cases h
    exact augment_exact s u v
  | retireRow d =>
    rw [step] at h
    cases h
    exact retire_row_exact s d
  | retireCol d =>
    rw [step] at h
    cases h
    exact retire_col_exact s d
  | reset =>
    rw [step] at h
    cases h
    exact reset_exact s

theorem run_exact (h : run s ops = some t) : eval t = ops.foldl dense (eval s) := by
  induction ops generalizing s with
  | nil => rw [run] at h; cases h; rfl
  | cons o ops ih =>
    rw [run] at h
    cases e : step s o with
    | none => rw [e] at h; contradiction
    | some z =>
      rw [e,Option.bind_some] at h
      rw [List.foldl_cons,←step_exact e]
      exact ih h


#print axioms initial_exact
#print axioms reset_exact
#print axioms augment_exact
#print axioms transpose_act
#print axioms four_reads
#print axioms act_push
#print axioms dot_rows
#print axioms dot_cols
#print axioms rows_exact
#print axioms cols_exact
#print axioms act_retire
#print axioms retire_row_exact
#print axioms retire_col_exact
#print axioms retire_both
#print axioms step_exact
#print axioms run_exact
end FiveStore
