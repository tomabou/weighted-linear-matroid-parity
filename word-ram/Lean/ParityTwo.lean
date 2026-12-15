import ParityRectSpec

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Two rows and any number of pairs. Entries need not be generic.
The equivalence uses the actual input basis predicate and works also
in characteristic two and when no parity basis exists.
-/
namespace ParityTwo
open Lean.Grind ParityCode ParityRectSpec ParityEnumerate ParityBridge ParityOptimal
  ParityLayout ParityBud

variable {F P : Type} [Field F] {u : Input F P}

theorem determinant (hm : u.m = 2) (i : Nat) :
    minor u.a u.rows (ends [pair i]) = det u i := by
  have rs : u.rows = [0,1] := by rw [Input.rows,hm]; rfl
  rw [rs]
  simp [pair,ends,minor,expand,det]
  grind

variable [DecidableEq F]
theorem two_columns (hm : u.m = 2) (i : Nat) :
    Basis u.a u.rows (ends [pair i]) ↔ det u i ≠ 0 := by
  have rs : u.rows = [0,1] := by rw [Input.rows,hm]; rfl
  have nd : u.rows.Nodup := by simp [rs]
  rw [← feasible_iff u.a u.rows [pair i] nd]
  simp only [feasible,decide_eq_true_eq,determinant hm]
  simp [rs,pair,ends]

theorem singleton (hm : u.m = 2) {use : Nat × Nat → Bool}
    (h : Basis u.a u.rows (ends (u.G.filter use))) :
    ∃ j, j < u.g ∧ det u j ≠ 0 ∧ u.G.filter use = [pair j] := by
  have len := h.1
  rw [ends_len,Input.rows,List.length_range,hm] at len
  obtain ⟨e,he⟩ := List.length_eq_one_iff.mp (show (u.G.filter use).length = 1 by omega)
  have mem : e ∈ u.G.filter use := by rw [he];exact List.mem_cons_self
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.mem_filter.mp mem).1
  rw [he] at h
  exact ⟨j,List.mem_range.mp hj,(two_columns hm j).mp h,he⟩

variable [IntModule P] [LE P]

omit [Field F] [DecidableEq F] [LE P] in
theorem price_one (u : Input F P) (i : Nat) :
    price u.w [pair i] = u.weight i := by
  have e : 2*i/2 = i := by omega
  simp [price,Input.w,pair,e,AddCommMonoid.add_zero]

theorem yes {i : Nat} (hm : u.m = 2) (hi : i < u.g) (hd : det u i ≠ 0)
    (hw : ∀ j, j < u.g → det u j ≠ 0 → u.weight i ≤ u.weight j) :
    u.right (some [pair i]) := by
  have mem : pair i ∈ u.G := List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
  refine ⟨⟨u.G.erase (pair i),List.perm_cons_erase mem⟩,(two_columns hm i).mpr hd,?_⟩
  intro use h
  obtain ⟨j,hj,hz,e⟩ := singleton hm h
  rw [e,price_one,price_one]
  exact hw j hj hz

theorem no (hm : u.m = 2) (h : ∀ j, j < u.g → det u j = 0) :
    u.right none := by
  intro use hb
  obtain ⟨i,hi,hz,_⟩ := singleton hm hb
  exact hz (h i hi)

def Winner (u : Input F P) (n : Nat) : Option Nat → Prop
  | none => ∀ j, j < n → det u j = 0
  | some i => i < n ∧ det u i ≠ 0 ∧
    ∀ j, j < n → det u j ≠ 0 → u.weight i ≤ u.weight j

variable [DecidableLE P] [Std.IsLinearOrder P]

omit [IntModule P] in
theorem take_ok (u : Input F P) (n : Nat) (a : Option Nat)
    (h : Winner u n a) : Winner u (n+1) (take u n a) := by
  rw [ParityRectSpec.take.eq_def]
  split
  · cases a <;> simp only [Winner] at h ⊢ <;> grind
  · rename_i hn
    cases a with
    | none =>
      simp only [Winner] at h ⊢
      grind
    | some i =>
      simp only [Winner] at h
      dsimp only
      split <;> simp only [Winner] <;> grind

omit [IntModule P] in
theorem scan_ok (u : Input F P) (n : Nat) : Winner u n (scan u n none) := by
  induction n with
  | zero => simp [scan,Winner]
  | succ n ih => exact take_ok _ _ _ ih

theorem optimal (u : Input F P) (hm : u.m = 2) : u.right (out (scan u u.g none)) := by
  have h := scan_ok u u.g
  cases he : scan u u.g none with
  | none =>
    rw [he] at h
    exact no hm h
  | some i =>
    rw [he] at h
    exact yes hm h.1 h.2.1 h.2.2

#print axioms determinant
#print axioms two_columns
#print axioms singleton
#print axioms price_one
#print axioms yes
#print axioms no
#print axioms take_ok
#print axioms scan_ok
#print axioms optimal
end ParityTwo
