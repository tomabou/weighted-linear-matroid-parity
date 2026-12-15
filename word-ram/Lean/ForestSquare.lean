import ParityInit

/-! A deterministic simultaneous solver over an arbitrary field.
The default branch for a missing pivot is ruled out by the square
kernel condition. List-based caches make the reference evaluator
share the reduced rectangles, while preserving extensional equality
even off the chosen display columns. No complexity bound for the
reference evaluator is asserted here. -/
namespace ForestSquare
open Lean.Grind ParityInsert ParityRank ParityProjection ParityBridge ParityBud

def tab {α : Type} (xs : List Nat) (f : Nat → α) :=
  let a := xs.map (fun i => (i,f i))
  fun k => match a.find? (fun p => p.1 == k) with
   | none => f k
   | some p => p.2

theorem tabEq {α : Type} (xs : List Nat) (f : Nat → α) : tab xs f = f := by
  funext k
  simp only [tab]
  split
  · rfl
  next p e =>
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some e)
    have ck := List.find?_some e
    have hi : i=k := eq_of_beq ck
    rw [hi]

abbrev Mat (F : Type) := Nat → Nat → F
variable {F : Type}

def cache (rs cs : List Nat) (A : Mat F) := tab rs (fun i => tab cs (A i))

theorem cacheEq (rs cs : List Nat) (A : Mat F) : cache rs cs A = A := by
  simp [cache,tabEq]

variable [Field F] [DecidableEq F]
def rhs (A B : Mat F) (x d : Nat) : Mat F :=
  fun i j => B i j - B x j / A x d * A i d

def gauss (cols : List Nat) : List Nat → List Nat → Mat F → Mat F → Mat F
  | [],_,_,_ => fun _ _ => 0
  | x::xs,C,A,B =>
    match C.find? (fun j => decide (A x j ≠ 0)) with
    | none => fun _ _ => 0
    | some d =>
      let E := C.erase d
      let v := gauss cols xs E (cache xs E (schur A x d)) (cache xs cols (rhs A B x d))
      cache C cols (fun i j => augment A x d E (fun k => v k j) (B x j) i)

variable {R C : List Nat} {A B : Mat F} {x y : Nat}

theorem solve (cols : List Nat) (nr : R.Nodup) (nc : C.Nodup)
    (sq : R.length = C.length) (reg : Free A R C) (B : Mat F) (j : Nat) :
    ∀ i ∈ R, mv A C (fun k => gauss cols R C A B k j) i = B i j := by
  induction R generalizing C A B with
  | nil => simp
  | cons x xs ih =>
    rw [gauss]
    cases e : C.find? (fun j => decide (A x j ≠ 0)) with
    | none =>
      obtain ⟨d,hd,nz⟩ := ParityInit.pivotExists nr
        (ParityInsertAug.transpose_free nr nc sq reg) List.mem_cons_self
      exact (List.find?_eq_none.mp e _ hd (decide_eq_true nz)).elim
    | some d =>
      have hd := List.mem_of_find?_eq_some e
      have ok := List.find?_some e
      have nz : A x d ≠ 0 := _root_.of_decide_eq_true ok
      have perm := List.perm_cons_erase hd
      have fresh := nc.not_mem_erase (a:=d)
      have small := shrink_free nz fresh (ParityPeel.reorder reg (.refl _) perm)
      have len : xs.length = (C.erase d).length := by
        rw [List.length_erase_of_mem hd,←sq,List.length_cons]; omega
      have eq := ih (List.nodup_cons.mp nr).2 (nc.erase d) len small (rhs A B x d)
      simp only [cacheEq]
      let E := C.erase d
      let v := fun k => gauss cols xs E (schur A x d) (rhs A B x d) k j
      let sol := augment A x d E v (B x j)
      have base : mv A (d::E) sol x = B x j := solve_aug nz fresh v (B x j)
      intro i hi
      change mv A C sol i = _
      refine (lin_perm _ perm).trans ?_
      rcases List.mem_cons.mp hi with rfl|m
      · exact base
      have red : mv (schur A x d) E sol i = rhs A B x d i j :=
        (mv_congr _ _ _ (fun _ ha => restrict_aug _ _ v _ fresh ha)).trans (eq i m)
      rw [(reduce_mv _ _ _ _ _ _).resolve_right nz,base,rhs] at red
      change mv A (d::E) sol i = B i j
      grind

omit [DecidableEq F] in
theorem solutionUnique (reg : Free A R C) {v w : Nat → F}
    (eq : ∀ i ∈ R, mv A C v i = mv A C w i) (j : Nat) (m : j ∈ C) : v j = w j := by
  have z := reg (fun k => 1 * v k - 1 * w k) (by
    intro i hi
    rw [dot_sub]
    have h : dot A C v i = dot A C w i := eq i hi
    rw [h]
    grind) j m
  grind

def eye (i j : Nat) : F := if i=j then 1 else 0

def inverse (A : Mat F) (R C : List Nat) := gauss R R C A eye

theorem inverseCol (nr : R.Nodup) (nc : C.Nodup) (sq : R.length = C.length)
    (reg : Free A R C) (j : Nat) :
    ∀ i ∈ R, mv A C (fun k => inverse A R C k j) i = eye i j :=
  solve R nr nc sq reg _ j

#print axioms tabEq
#print axioms cacheEq
#print axioms solve
#print axioms solutionUnique
#print axioms inverseCol
end ForestSquare
