import ParityConverse
import ParityShieldPass

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-!
Changing strict entries need not preserve an arbitrary minor. In a
balanced minor every nonzero determinant term is forced onto tight
positions, so equality of the tight entries suffices even if there is
cancellation. This file also handles a pair with only its tip in a minor.
-/
namespace ParityShieldDet
open Lean.Grind ParityBud ParityBridge ParityRank ParityOptimal ParityConverse
  ParityInsertFlow ParityPeelPass ParityFixDual
variable {V F : Type} [Field F] {M N : V → V → F} {xs ys : List V}

def Uses (M : V → V → F) (xs ys : List V) (es : List (V × V)) : Prop :=
  (ends es).Perm (xs++ys) ∧ (∀ e ∈ es, e.1 ∈ xs ∧ e.2 ∈ ys) ∧
    ∀ e ∈ es, M e.1 e.2 ≠ 0

theorem extend {x y : V} {zs : List V} {es : List (V × V)}
    (p : ys.Perm (y::zs)) (a : M x y ≠ 0) (h : Uses M xs zs es) :
    Uses M (x::xs) ys ((x,y)::es) := by
  obtain ⟨q,mem,nz⟩ := h
  have step : (y :: ends es).Perm (xs ++ y::zs) :=
    (q.cons y).trans List.perm_middle.symm
  refine ⟨(step.trans (p.symm.append_left xs)).cons x, ?_, ?_⟩
  · intro e he
    rw [p.mem_iff]
    rcases List.mem_cons.mp he with rfl|ht
    · exact ⟨List.mem_cons_self,List.mem_cons_self⟩
    · exact ⟨List.mem_cons_of_mem _ (mem _ ht).1,List.mem_cons_of_mem _ (mem _ ht).2⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl|ht
    · exact a
    · exact nz _ ht

theorem choose (h : minor M xs ys ≠ 0) : ∃ es, Uses M xs ys es := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨[],.refl _,by simp,by simp⟩
    | cons y ys => simp [minor] at h
  | cons x xs ih =>
    rw [minor] at h
    obtain ⟨y,zs,p,a,n⟩ := expand_term _ _ _ _ h
    obtain ⟨es,b⟩ := ih n
    exact ⟨_,extend (by simpa using p) a b⟩

theorem congr_expand (f g : V → F) (r s : List V → F) (pre ys : List V)
    (h : ∀ y zs, (pre++ys).Perm (y::zs) → f y * r zs = g y * s zs) :
    expand f r pre ys = expand g s pre ys := by
  induction ys generalizing pre with
  | nil => rfl
  | cons y ys ih =>
    rw [expand,expand,h y _ List.perm_middle,ih]
    intro z zs h₀
    rw [List.append_assoc,List.singleton_append] at h₀
    exact h z zs h₀

theorem transfer (h : ∀ es, Uses M xs ys es ∨ Uses N xs ys es →
    ∀ e ∈ es, M e.1 e.2 = N e.1 e.2) :
    minor M xs ys = minor N xs ys := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    rw [minor,minor]
    apply congr_expand
    intro y zs p
    simp only [List.nil_append] at p
    by_cases eq : M x y = N x y
    · by_cases a : M x y = 0
      · rw [←eq,a]; grind
      rw [eq]
      apply congrArg (fun v => N x y * v)
      apply ih
      intro es he e hem
      have rel : Uses M (x::xs) ys ((x,y)::es) ∨ Uses N (x::xs) ys ((x,y)::es) :=
        he.imp (extend p a) (extend p (eq ▸ a))
      exact h _ rel e (List.mem_cons_of_mem _ hem)
    · have z : M x y * minor M xs zs = 0 := by
        by_cases a : M x y = 0
        · grind
        by_cases v : minor M xs zs = 0
        · grind
        obtain ⟨es,he⟩ := choose v
        exact False.elim (eq (h _ (.inl (extend p a he)) _ List.mem_cons_self))
      rw [z]
      by_cases a : N x y = 0
      · grind
      by_cases v : minor N xs zs = 0
      · grind
      obtain ⟨es,he⟩ := choose v
      exact False.elim (eq (h _ (.inr (extend p a he)) _ List.mem_cons_self))

theorem restrict (a : Free M xs ys) (same : ∀ x ∈ xs, ∀ y ∈ ys, N x y = M x y) :
    Free N xs ys := by
  intro b h
  apply a
  intro i hi
  rw [←h _ hi]
  apply congr_lin
  intro j hj
  rw [same i hi j hj]

variable [DecidableEq V]
theorem contains {p : Gate V} (h : Free M xs ys) (nd : ys.Nodup)
    (l : p.row ∈ xs ∨ ∀ i ∈ xs, p.mark i = false)
    (r : p.col ∈ ys ∨ ∀ j ∈ ys, p.mark j = true) :
    Free (fix M p) xs ys := by
  let zero : V → V → F := fun _ _ => 0
  have rep : Represents zero [] [] [] xs ys M zero := ⟨h, by simp, by simp⟩
  have hh : Free (rows M p.row (coeffR M p)) xs ys := by
    rcases l with a|a
    · exact (rows_ok rep a (row_zero p M)).pivot
    apply restrict h
    intro x hx y _
    simp [rows,coeffR,useR,a x hx]
    <;> grind
  rcases r with a|a
  · have r' : Represents zero [] [] [] xs ys (rows M p.row (coeffR M p)) zero :=
      ⟨hh, by simp, by simp⟩
    exact (cols_ok r' a nd (col_zero p M)).pivot
  apply restrict hh
  intro x _ y hy
  simp [fix,cols,coeffC,useC,a y hy]
  <;> grind

#print axioms extend
#print axioms choose
#print axioms congr_expand
#print axioms transfer
#print axioms restrict
#print axioms contains
end ParityShieldDet
