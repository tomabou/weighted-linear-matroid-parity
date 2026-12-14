import ParityBR
import ParityConverse

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-!
Unique ordinary perfect matching of the symmetric support of an exchange
rectangle implies nonzero Laplace determinant and trivial column kernel.
No determinant expansion with an unspecified parity sign is assumed.
-/
namespace ParityNonzero
open Lean.Grind ParityBR ParityOptimal ParityConverse ParityRank
variable {V F : Type} [Field F]
variable {A : V → V → F} {R C : List V} {x y : V} {m : V → V}

def edge (A : V → V → F) (R C : List V) (i j : V) :=
  (i ∈ R ∧ j ∈ C ∧ A i j ≠ 0) ∨ (j ∈ R ∧ i ∈ C ∧ A j i ≠ 0)

def graph (A : V → V → F) (R C : List V) : Graph V :=
  ⟨edge A R C, fun _ => False⟩

structure Pair (A : V → V → F) (R C : List V) (m : V → V) : Prop where
  row : ∀ i ∈ R, m i ∈ C ∧ m (m i) = i ∧ A i (m i) ≠ 0
  col : ∀ j ∈ C, m j ∈ R ∧ m (m j) = j

def Only (A : V → V → F) (R C : List V) (m : V → V) :=
  Pair A R C m ∧ ∀ n, Pair A R C n → ∀ i ∈ R, n i = m i

theorem as_match (d : (R++C).Nodup) (t : Pair A R C m) :
    Match (graph A R C) (fun i => i ∈ R++C) m := by
  have h := (List.nodup_append.mp d).2.2
  have cut (i : V) (hi : i ∈ R++C) : edge A R C i (m i) ∧ m (m i) = i := by
    rcases List.mem_append.mp hi with a|a
    · obtain ⟨p,q,r⟩ := t.row i a
      exact ⟨.inl ⟨a,p,r⟩,q⟩
    · obtain ⟨p,q⟩ := t.col i a
      exact ⟨.inr ⟨p,a,by simpa only [q] using (t.row _ p).2.2⟩,q⟩
  refine ⟨?_,fun i hi => (cut i hi).2,?_,fun i hi => (cut i hi).1,?_⟩
  · intro i hi
    rcases (cut i hi).1 with a|a
    · exact List.mem_append.mpr (.inr a.2.1)
    · exact List.mem_append.mpr (.inl a.1)
  · intro i hi
    rcases (cut i hi).1 with a|a
    · exact h _ a.1 _ a.2.1
    · exact Ne.symm (h _ a.1 _ a.2.1)
  · intro c hc; contradiction

theorem to_pair (d : (R++C).Nodup) (t : Match (graph A R C) (fun i => i ∈ R++C) m) :
    Pair A R C m := by
  have h := (List.nodup_append.mp d).2.2
  constructor
  · intro i hi
    have v : i ∈ R++C := List.mem_append.mpr (.inl hi)
    rcases t.edge i v with a|a
    · exact ⟨a.2.1,t.inv i v,a.2.2⟩
    · exact False.elim (h _ hi _ a.2.1 rfl)
  · intro i hi
    have v : i ∈ R++C := List.mem_append.mpr (.inr hi)
    rcases t.edge i v with a|a
    · exact False.elim (h _ a.1 _ hi rfl)
    · exact ⟨a.1,t.inv i v⟩

variable [DecidableEq V]

def splice (x y : V) (m : V → V) (i : V) :=
  if i = x then y else if i = y then x else m i

theorem grow (d : (x::R ++ C).Nodup) (hy : y ∈ C) (a : A x y ≠ 0)
    (t : Pair A R (C.erase y) m) :
    Pair A (x::R) C (splice x y m) := by
  obtain ⟨dx,dc,cross⟩ := List.nodup_append.mp d
  have ne := cross x List.mem_cons_self y hy
  have r (i : V) (hi : i ∈ R) : splice x y m i = m i := by
    have nx : i ≠ x := fun e => (List.nodup_cons.mp dx).1 (e ▸ hi)
    have ny := cross i (List.mem_cons_of_mem _ hi) y hy
    simp [splice,nx,ny]
  have c (i : V) (hi : i ∈ C.erase y) : splice x y m i = m i := by
    have ⟨ny,ci⟩ := dc.mem_erase_iff.mp hi
    have nx := Ne.symm (cross x List.mem_cons_self i ci)
    simp [splice,nx,ny]
  constructor
  · intro i hi
    rcases List.mem_cons.mp hi with e|h
    · subst i; simp [splice,hy,Ne.symm ne,a]
    · obtain ⟨p,q,s⟩ := t.row _ h
      rw [r i h,c _ p]
      exact ⟨List.mem_of_mem_erase p,q,s⟩
  · intro i hi
    by_cases e : i = y
    · subst i; simp [splice,Ne.symm ne]
    · have h := dc.mem_erase_iff.mpr ⟨e,hi⟩
      obtain ⟨p,q⟩ := t.col _ h
      rw [c i h,r _ p]
      exact ⟨List.mem_cons_of_mem _ p,q⟩

theorem shrink (d : (x::R ++ C).Nodup) (t : Only A (x::R) C m) :
    Only A R (C.erase (m x)) m := by
  obtain ⟨dx,dc,_⟩ := List.nodup_append.mp d
  obtain ⟨hy,hx,a⟩ := t.1.row x List.mem_cons_self
  constructor
  · constructor
    · intro i hi
      obtain ⟨p,q,s⟩ := t.1.row _ (List.mem_cons_of_mem _ hi)
      have ne : m i ≠ m x := fun e => (List.nodup_cons.mp dx).1
        ((q.symm.trans ((congrArg m e).trans hx)) ▸ hi)
      exact ⟨dc.mem_erase_iff.mpr ⟨ne,p⟩,q,s⟩
    · intro j hj
      have ⟨n,h⟩ := dc.mem_erase_iff.mp hj
      obtain ⟨p,q⟩ := t.1.col j h
      exact ⟨(List.mem_cons.mp p).resolve_left (fun e => n (q.symm.trans (congrArg m e))),q⟩
  · intro n hn i hi
    have h := t.2 _ (grow d hy a hn) i (List.mem_cons_of_mem _ hi)
    have nx : i ≠ x := fun e => (List.nodup_cons.mp dx).1 (e ▸ hi)
    have ny := (List.nodup_append.mp d).2.2 i (List.mem_cons_of_mem _ hi) _ hy
    simpa [splice,nx,ny] using h

theorem from_minor (d : (R++C).Nodup) (hn : minor A R C ≠ 0) :
    ∃ m, Pair A R C m := by
  induction R generalizing C with
  | nil =>
    cases C with
    | nil => exact ⟨id,by constructor <;> simp⟩
    | cons => simp [minor] at hn
  | cons x R ih =>
    rw [minor] at hn
    obtain ⟨y,S,p,a,h⟩ := expand_term _ _ _ _ hn
    rw [List.nil_append] at p
    have dr := (p.append_left R).nodup_iff.mp (List.nodup_cons.mp d).2
    have hy := p.mem_iff.mpr List.mem_cons_self
    have dS := List.nodup_append.mp dr
    obtain ⟨m,t⟩ := ih (C:=S) (List.nodup_append.mpr
      ⟨dS.1,(List.nodup_cons.mp dS.2.1).2,fun i hi j hj =>
        dS.2.2 _ hi _ (List.mem_cons_of_mem _ hj)⟩) h
    have perm := List.Perm.cons_inv ((List.perm_cons_erase hy).symm.trans p)
    exact ⟨_,grow d hy a ⟨fun i hi => ⟨perm.mem_iff.mpr (t.row i hi).1,(t.row i hi).2⟩,
      fun j hj => t.col j (perm.mem_iff.mp hj)⟩⟩

theorem all_zero (r : V → F) (g : List V → F) (C : List V) (d : C.Nodup)
    (pre rest : List V) (eq : C = pre ++ rest)
    (hz : ∀ j ∈ rest, r j ≠ 0 → g (C.erase j) = 0) :
    expand r g pre rest = 0 := by
  induction rest generalizing pre with
  | nil => rfl
  | cons j js ih =>
    have dj := List.nodup_append.mp (eq ▸ d : (pre ++ j::js).Nodup)
    have no : j ∉ pre := fun h => dj.2.2 _ h j List.mem_cons_self rfl
    have del : C.erase j = pre ++ js := by rw [eq,List.erase_append_right _ no,List.erase_cons_head]
    rw [expand,ih (pre++[j]) (by simpa using eq)
      (fun k hk => hz k (List.mem_cons_of_mem _ hk)),←del]
    by_cases e : r j = 0
    · rw [e]; grind
    · rw [hz j List.mem_cons_self e]; grind

/-- A row expansion with exactly one admissible column cannot cancel. -/
theorem isolate (r : V → F) (g : List V → F) (C : List V) (d : C.Nodup)
    (hn : r y ≠ 0) (hg : g (C.erase y) ≠ 0)
    (only : ∀ j ∈ C, r j ≠ 0 → g (C.erase j) ≠ 0 → j = y)
    (pre rest : List V) (eq : C = pre ++ rest) (hy : y ∈ rest) :
    expand r g pre rest ≠ 0 := by
  induction rest generalizing pre with
  | nil => simp at hy
  | cons j js ih =>
    have dj := List.nodup_append.mp (eq ▸ d : (pre ++ j::js).Nodup)
    have no : j ∉ pre := fun h => dj.2.2 _ h j List.mem_cons_self rfl
    have del : C.erase j = pre ++ js := by rw [eq,List.erase_append_right _ no,List.erase_cons_head]
    have hj : j ∈ C := by rw [eq]; simp
    rw [expand]
    by_cases e : j = y
    · subst j
      have zero : expand r g (pre++[y]) js = 0 := by
        apply all_zero r g C d _ _ (by simpa using eq)
        intro k hk ha
        apply Classical.byContradiction; intro nn
        have hm : k ∈ C := by rw [eq]; simp [hk]
        have e := only k hm ha nn
        exact (List.nodup_cons.mp dj.2.1).1 (e ▸ hk)
      rw [zero,←del]
      have := Field.mul_inv_cancel hn
      have := Field.mul_inv_cancel hg
      grind
    · have zero : r j * g (pre ++ js) = 0 := by
        by_cases a : r j = 0
        · rw [a]; grind
        have b : g (C.erase j) = 0 :=
          Classical.byContradiction (fun w => e (only _ hj a w))
        rw [←del,b]; grind
      have tail :=  ih (pre++[j]) (by simpa using eq) ((List.mem_cons.mp hy).resolve_left (Ne.symm e))
      rw [zero]; grind

theorem regular (d : (R++C).Nodup) (h : Only A R C m) :
    R.length = C.length ∧ minor A R C ≠ 0 := by
  induction R generalizing C with
  | nil =>
    cases C with
    | nil => exact ⟨rfl,Ne.symm Field.zero_ne_one⟩
    | cons y ys => exact False.elim (List.not_mem_nil (h.1.col _ List.mem_cons_self).1)
  | cons x R ih =>
    have ⟨hy,_,ha⟩ := h.1.row x List.mem_cons_self
    have ⟨_,dc,cross⟩ := List.nodup_append.mp d
    have sub (j : V) : (R ++ C.erase j).Nodup :=
      List.nodup_append.mpr ⟨(List.nodup_append.mp (List.nodup_cons.mp d).2).1,
        dc.erase j,fun i hi k hk => cross i (List.mem_cons_of_mem _ hi) k
          (List.mem_of_mem_erase hk)⟩
    obtain ⟨size,hg⟩ := ih (sub _) (shrink d h)
    constructor
    · rw [List.length_erase_of_mem hy] at size
      have := List.length_pos_of_mem hy
      rw [List.length_cons]; omega
    · rw [minor]
      apply isolate _ _ _ dc ha hg _ [] C rfl hy
      intro j hj he hn
      obtain ⟨n,hn⟩ := from_minor (sub _) hn
      have t := h.2 _ (grow d hj he hn) x List.mem_cons_self
      simpa [splice] using t

theorem nonsingular (d : (R++C).Nodup)
    (h : Unique (graph A R C) (fun i => i ∈ R++C)) :
    R.length = C.length ∧ minor A R C ≠ 0 ∧ Free A R C := by
  obtain ⟨t,ht,hu⟩ := h
  have o : Only A R C t := ⟨to_pair d ht,
    fun n hn i hi => hu n (as_match d hn) _ (List.mem_append.mpr (.inl hi))⟩
  have ⟨size,det⟩ := regular d o
  exact ⟨size,det,minor_free _ _ _ det⟩

#print axioms as_match
#print axioms to_pair
#print axioms grow
#print axioms shrink
#print axioms from_minor
#print axioms all_zero
#print axioms isolate
#print axioms regular
#print axioms nonsingular
end ParityNonzero
