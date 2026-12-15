import ParityInsert

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
# Arbitrary dummy shears, grafts and interleaved local histories
The only structural restriction on an elementary shear is that a dummy
axis is used as donor, and its own coefficient is zero. Coefficients can
be selected after seeing the current table. The witness changes online.
-/
namespace ParityInsertFlow
open Lean.Grind ParityBud ParityRank ParityBridge ParityInsert ParityProjection
variable {R V F : Type} [Field F]
variable {A : R → V → F} {rs : List R} {B N D E : List V} {M K : V → V → F}
variable {t d : V} {u : V → F}

def rows (M : V → V → F) (t : V) (u : V → F) (i j : V) := M i j - u i * M t j
def cols (M : V → V → F) (d : V) (u : V → F) (i j : V) := M i j - u j * M i d

theorem rows_mv (M : V → V → F) (t : V) (u : V → F) (E : List V) (v : V → F) (i : V) :
    mv (rows M t u) E v i = mv M E v i - u i * mv M E v t := by
  induction E with
  | nil => simp only [mv,lin,List.map_nil,List.sum_nil]; grind
  | cons x xs ih => simp only [mv,cons_lin,rows] at ih ⊢; grind

theorem rows_ok (h : Represents A rs B N D E M K) (ht : t ∈ D) (hu : u t = 0) :
    Represents A rs B N D E (rows M t u) K := by
  refine ⟨?_,?_,?_⟩
  · intro v hz
    have f (x : V) (hx : x ∈ D) : mv M E v x - u x * mv M E v t = 0 :=
      (rows_mv _ _ _ _ _ _).symm.trans (hz x hx)
    have he := f t ht
    apply h.pivot v
    intro x hx
    have := f x hx
    change mv M E v x = 0
    grind
  · intro x hx y hy
    rw [rows_mv,h.solve x hx y hy,h.solve _ ht y hy,rows]
  · intro i hi y hy
    rw [←h.real i hi y hy]
    apply mv_congr
    intro x _
    rw [sch,sch,rows_mv,h.solve _ ht y hy,rows]
    grind

variable [DecidableEq V]

/-- Change the coefficient of the dummy column d. -/
def addAt (d : V) (v : V → F) (c : F) (j : V) := if j = d then v j + c else v j

def value (u v : V → F) (E : List V) := lin E (fun e => u e * v e)

theorem value_add (hu : u d = 0) (v : V → F) (E : List V) (c : F) :
    value u (addAt d v c) E = value u v E := by
  apply congr_lin
  intro x _
  rw [addAt]
  grind

omit [DecidableEq V] in
theorem cols_mv (M : V → V → F) (d : V) (u : V → F) (E : List V) (v : V → F) (i : V) :
    mv (cols M d u) E v i = mv M E v i - M i d * value u v E := by
  induction E with
  | nil => simp only [mv,value,lin,List.map_nil,List.sum_nil]; grind
  | cons x xs ih => simp only [mv,value,cons_lin,cols] at ih ⊢; grind

theorem mv_addAt (M : V → V → F) (hd : d ∈ E) (hn : E.Nodup) (v : V → F) (c : F) (i : V) :
    mv M E (addAt d v c) i = mv M E v i + M i d * c := by
  have hp := List.perm_cons_erase hd
  have m (b : V → F) : mv M E b i = M i d*b d + mv M (E.erase d) b i :=
    lin_perm (fun x => M i x * b x) hp
  have eq : mv M (E.erase d) (addAt d v c) i = mv M (E.erase d) v i := by
    apply mv_congr
    intro x hx
    exact if_neg (fun e : x=d => hn.not_mem_erase (e ▸ hx))
  rw [m,m v,eq,addAt,if_pos rfl]
  grind

def colsK (K : V → V → F) (E : List V) (d : V) (u : V → F) (e y : V) :=
  addAt d (fun x => K x y) (value u (fun x => K x y) E - u y) e

theorem cols_ok (h : Represents A rs B N D E M K) (hd : d ∈ E) (hn : E.Nodup) (hu : u d = 0) :
    Represents A rs B N D E (cols M d u) (colsK K E d u) := by
  have eq (i y : V) : mv (cols M d u) E (fun e => colsK K E d u e y) i =
      mv M E (fun e => K e y) i - u y * M i d := by
    change mv (cols M d u) E (addAt d (fun x => K x y) (value u (fun x => K x y) E - u y)) i = _
    rw [cols_mv,mv_addAt M hd hn,value_add hu]
    grind
  refine ⟨?_,?_,?_⟩
  · intro v hz
    have ha : ∀ e ∈ E, addAt d v (-(value u v E)) e = 0 := by
      apply h.pivot
      intro i hi
      have ht : mv (cols M d u) E v i = 0 := hz _ hi
      change mv M E _ i = 0
      rw [cols_mv] at ht
      rw [mv_addAt M hd hn]
      grind
    have eqv : value u v E = 0 := by
      rw [←value_add hu v E (-(value u v E))]
      apply zero_lin
      intro e he
      rw [ha _ he]
      grind
    intro e he
    have hz := ha e he
    rw [addAt,eqv] at hz
    grind
  · intro i hi y hy
    rw [eq,h.solve _ hi y hy,cols]
  · intro i hi y hy
    rw [←h.real i hi y hy]
    apply mv_congr
    intro x _
    rw [sch,sch,eq,cols]
    grind

/-- Includes equality-only grafts and equalities with dummy recipients. -/
theorem graft (h : Represents A rs B N D E M K) (hd : d ∈ E) (hn : E.Nodup)
    (r : V) {mask : V → Bool} (hm : mask d = false) :
    Represents A rs B N D E (repair M r d mask) (colsK K E d (alpha mask M r d)) := by
  have he : repair M r d mask = cols M d (alpha mask M r d) := by
    funext i j
    cases hj : mask j <;> simp only [cols,alpha,repair,schur,hj,Bool.false_eq_true,↓reduceIte] <;> grind
  rw [he]
  exact cols_ok h hd hn (by simp [alpha,hm])

omit [DecidableEq V] in
theorem graft_row (h : Represents A rs B N D E M K) (ht : t ∈ D)
    (r : V) {mask : V → Bool} (hm : mask t = false) :
    Represents A rs B N D E (turn (repair (turn M) r t mask)) K := by
  have he : turn (repair (turn M) r t mask) = rows M t (alpha mask (turn M) r t) := by
    funext i j
    cases hi : mask i <;> simp only [rows,alpha,repair,schur,turn,hi,Bool.false_eq_true,↓reduceIte] <;> grind
  rw [he]
  exact rows_ok h ht (by simp [alpha,hm])

def Typed (D E : List V) (e : Op V) :=
  e.y ≠ e.d ∧ if e.row then e.d ∈ D else e.d ∈ E

def nextK (M K : V → V → F) (E : List V) (e : Op V) :=
  if e.row then K else colsK K E e.d (alpha (fun j => decide (j=e.y)) M e.r e.d)

theorem project (h : Represents A rs B N D E M K) (hn : E.Nodup) (e : Op V)
    (he : Typed D E e) :
    Represents A rs B N D E (perform M e) (nextK M K E e) := by
  let mask := fun j => decide (j=e.y)
  have hm : mask e.d = false := by simp [mask,Ne.symm he.1]
  have eq (L : V → V → F) : col L e = repair L e.r e.d mask := by
    funext i j
    by_cases hj : j = e.y <;> simp [col,mask,repair,schur,hj]
  obtain ⟨_,hd⟩ := he
  rw [perform,nextK]
  split
  next r => rw [eq]; exact graft_row h (by simpa [r] using hd) e.r hm
  next r => rw [eq]; exact graft h (by simpa [r] using hd) hn e.r hm

def updateK (E : List V) (M K : V → V → F) : List (Op V) → V → V → F
  | [] => K
  | e::es => updateK E (perform M e) (nextK M K E e) es

theorem projections (h : Represents A rs B N D E M K) (hn : E.Nodup)
    {es : List (Op V)} (he : ∀ e ∈ es, Typed D E e) :
    Represents A rs B N D E (runAll M es) (updateK E M K es) := by
  induction es generalizing M K with
  | nil => exact h
  | cons e es ih =>
    exact ih (project h hn e (he _ List.mem_cons_self)) (fun f hf => he _ (List.mem_cons_of_mem _ hf))

variable {P : Type} [IntModule P] [LE P] [DecidableLE P]

theorem trials (h : Represents A rs B N D E M K) (hn : E.Nodup)
    {es : List (Op V)} (he : ∀ e ∈ es, Typed D E e) (p : V → P) (u : P) :
    ∃ L, Represents A rs B N D E (trial p u M es) L := by
  induction es generalizing M K with
  | nil => exact ⟨K,h⟩
  | cons e es ih =>
    rw [trial]
    split
    · exact ih (project h hn e (he _ List.mem_cons_self)) (fun f hf => he _ (List.mem_cons_of_mem _ hf))
    · exact ⟨K,h⟩

#print axioms rows_mv
#print axioms rows_ok
#print axioms value_add
#print axioms cols_mv
#print axioms mv_addAt
#print axioms cols_ok
#print axioms graft
#print axioms graft_row
#print axioms project
#print axioms projections
#print axioms trials
end ParityInsertFlow
