import ParityWitness
import ParityEntrance
import ParityProjection

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
# Inserting and removing dummy pivots over an arbitrary field

All matrix identities are relative to the indicated row and column lists.
The new dummy row is t and the new dummy column d. Their roles as bud and
tip can be in either order. The coefficient table K is constructed explicitly.
-/
namespace ParityInsert
open Lean.Grind ParityBud ParityRank ParityBridge
variable {R V F : Type} [Field F]
variable {A : R → V → F} {rs : List R} {B N D E : List V} {M K : V → V → F}
variable {t d : V}

/-- Elementary substitution for any right-hand side, not just zero. -/
theorem reduce_mv (M : V → V → F) (t d : V) (E : List V) (v : V → F) (i : V) :
    mv (schur M t d) E v i = mv M (d::E) v i -
      (mv M (d::E) v t / M t d)*M i d ∨ M t d = 0 := by
  by_cases hp : M t d = 0
  · exact .inr hp
  left
  have a : mv (schur M t d) E v i = mv M E v i - (mv M E v t / M t d) * M i d := by
    induction E with
    | nil => simp only [mv,lin,List.map_nil,List.sum_nil,Field.div_eq_mul_inv]; grind
    | cons x xs ih =>
      simp only [mv,cons_lin,schur,Field.div_eq_mul_inv] at ih ⊢
      grind
  rw [a]
  change _ = (M i d*v d + mv M E v i) - ((M t d*v d + mv M E v t) / M t d) * M i d
  simp only [Field.div_eq_mul_inv]
  have := Field.mul_inv_cancel hp
  grind

theorem reduce_sch (hp : M t d ≠ 0) {y : V}
    (row : mv M (d::E) (fun e => K e y) t = M t y) (i : V) :
    sch (schur M t d) K E i y = sch M K (d::E) i y := by
  rw [sch,(reduce_mv M t d E (fun e => K e y) i).resolve_right hp,row,sch,schur]
  grind

theorem enlarge_free (hp : M t d ≠ 0) (hf : Free (schur M t d) D E) :
    Free M (t::D) (d::E) := by
  intro v hz
  have ht : mv M (d::E) v t = 0 := hz _ List.mem_cons_self
  have old : ∀ e ∈ E, v e = 0 := by
    apply hf
    intro i hi
    have h : mv M (d::E) v i = 0 := hz i (List.mem_cons_of_mem _ hi)
    change mv (schur M t d) E v i = 0
    rw [(reduce_mv _ _ _ _ _ _).resolve_right hp,ht,h,Field.div_eq_mul_inv]
    grind
  have z : mv M E v t = 0 := by
    apply zero_lin
    intro e he
    rw [old _ he]
    grind
  change M t d*v d + mv M E v t = 0 at ht
  intro e he
  rcases List.mem_cons.mp he with rfl | h
  · have := Field.mul_inv_cancel hp
    grind
  · exact old e h

variable [DecidableEq V]
def augment (M : V → V → F) (t d : V) (E : List V) (v : V → F) (b : F) (e : V) :=
  if e = d then (b - mv M E v t) / M t d else v e

theorem restrict_aug (M : V → V → F) (t : V) (v : V → F) (b : F)
    (fresh : d ∉ E) {e : V} (he : e ∈ E) :
    augment M t d E v b e = v e :=
  if_neg (fun h : e = d => fresh (h ▸ he))

theorem solve_aug (hp : M t d ≠ 0) (fresh : d ∉ E) (v : V → F) (b : F) :
    mv M (d::E) (augment M t d E v b) t = b := by
  have eq : mv M E (augment M t d E v b) t = mv M E v t :=
    mv_congr _ _ _ (fun _ h => restrict_aug _ _ _ _ fresh h)
  change M t d * augment M t d E v b d + mv M E (augment M t d E v b) t = _
  rw [eq,augment,if_pos rfl,Field.div_eq_mul_inv]
  have := Field.mul_inv_cancel hp
  grind

theorem shrink_free (hp : M t d ≠ 0) (fresh : d ∉ E) (hf : Free M (t::D) (d::E)) :
    Free (schur M t d) D E := by
  intro v hv e he
  let u := augment M t d E v 0
  have ht := solve_aug hp fresh v 0
  have hz : ∀ i ∈ t::D, dot M (d::E) u i = 0 := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ht
    have e₀ : mv (schur M t d) E (augment M t d E v 0) i = 0 :=
      (mv_congr _ _ _ (fun _ h => restrict_aug _ _ _ _ fresh h)).trans (hv i hi)
    rw [(reduce_mv _ _ _ _ _ _).resolve_right hp,ht,Field.div_eq_mul_inv] at e₀
    change mv M (d::E) (augment M t d E v 0) i = 0
    grind
  exact (restrict_aug M t v 0 fresh he).symm.trans (hf u hz _ (List.mem_cons_of_mem _ he))

theorem expand (hp : M t d ≠ 0) (fresh : d ∉ E)
    (h : Represents A rs B N (t::D) (d::E) M K) :
    Represents A rs B N D E (schur M t d) K := by
  refine ⟨shrink_free hp fresh h.pivot,?_,?_⟩
  · intro i hi y hy
    rw [(reduce_mv _ _ _ _ _ _).resolve_right hp,h.solve i (List.mem_cons_of_mem _ hi) y hy,
      h.solve t List.mem_cons_self y hy,schur]
  · intro i hi y hy
    rw [←h.real i hi y hy]
    apply mv_congr
    exact fun x _ => reduce_sch hp (h.solve _ List.mem_cons_self y hy) x

def extendK (M K : V → V → F) (t d : V) (E : List V) (x y : V) :=
  augment M t d E (fun e => K e y) (M t y) x

theorem insert (hp : M t d ≠ 0) (fresh : d ∉ E)
    (h : Represents A rs B N D E (schur M t d) K) :
    Represents A rs B N (t::D) (d::E) M (extendK M K t d E) := by
  have row (y : V) : mv M (d::E) (fun e => extendK M K t d E e y) t = M t y :=
    solve_aug hp fresh _ _
  have old (x y : V) : mv (schur M t d) E (fun e => extendK M K t d E e y) x =
      mv (schur M t d) E (fun e => K e y) x :=
    mv_congr _ _ _ (fun _ he => restrict_aug _ _ _ _ fresh he)
  refine ⟨enlarge_free hp h.pivot,?_,?_⟩
  · intro i hi y hy
    rcases List.mem_cons.mp hi with rfl | hi
    · exact row y
    have eq := (old i y).trans (h.solve i hi y hy)
    rw [(reduce_mv _ _ _ _ _ _).resolve_right hp,row,schur] at eq
    grind
  · intro i hi y hy
    rw [←h.real i hi y hy]
    apply mv_congr
    intro x _
    rw [← reduce_sch hp (row y) x,sch,sch,old]

omit [DecidableEq V] in
theorem replace {M' : V → V → F} (h : Represents A rs B N D E M K)
    (he : ∀ i ∈ B++D, ∀ y ∈ N++E, M' i y = M i y) :
    Represents A rs B N D E M' K := by
  have eq (i : V) (hi : i ∈ B++D) (v : V → F) : mv M' E v i = mv M E v i := by
    apply congr_lin
    intro e hel
    rw [he _ hi _ (List.mem_append.mpr (.inr hel))]
  refine ⟨?_,?_,?_⟩
  · intro v hz
    apply h.pivot v
    intro i hi
    exact (eq i (List.mem_append.mpr (.inr hi)) v).symm.trans (hz i hi)
  · intro i hi y hy
    have h₀ : i ∈ B++D := List.mem_append.mpr (.inr hi)
    rw [eq _ h₀,he i h₀ _ (List.mem_append.mpr (.inl hy)),h.solve _ hi y hy]
  · intro i hi y hy
    rw [←h.real i hi y hy]
    apply mv_congr
    intro x hx
    have h₀ : x ∈ B++D := List.mem_append.mpr (.inl hx)
    rw [sch,sch,eq _ h₀,he x h₀ _ (List.mem_append.mpr (.inl hy))]


omit [DecidableEq V] in
theorem permute {D' E' : List V} (h : Represents A rs B N D E M K)
    (hd : D.Perm D') (he : E.Perm E') :
    Represents A rs B N D' E' M K := by
  have eq (v : V → F) (x : V) : mv M E v x = mv M E' v x :=
    lin_perm (fun e => M x e * v e) he
  refine ⟨?_,?_,?_⟩
  · intro v hz e hm
    apply h.pivot v _ _ (he.mem_iff.mpr hm)
    intro x hx
    exact (eq _ _).trans (hz x (hd.mem_iff.mp hx))
  · intro x hx y hy
    rw [← eq,h.solve x (hd.mem_iff.mpr hx) y hy]
  · intro i hi y hy
    rw [←h.real i hi y hy]
    apply mv_congr
    intro x _
    rw [sch,sch,eq]

/-- The normalized dummy pivot is -1. No restriction on u or v is needed
for preservation of the input matrix. -/
def border (M : V → V → F) (t d : V) (u v : V → F) (x y : V) : F :=
  if x = t then if y = d then -1 else v y
  else if y = d then u x else M x y - v y * u x

theorem unit (M : V → V → F) (t d : V) (u v : V → F) :
    border M t d u v t d ≠ 0 := by
  simp only [border,↓reduceIte]
  grind

theorem recover (M : V → V → F) {x y : V} (u v : V → F) (hx : x ≠ t) (hy : y ≠ d) :
    schur (border M t d u v) t d x y = M x y := by
  have he := Field.mul_inv_cancel (unit M t d u v)
  simp only [schur,border,↓reduceIte,if_neg hx,if_neg hy,Field.div_eq_mul_inv] at he ⊢
  grind

theorem grow (h : Represents A rs B N D E M K) (ht : t ∉ B++D) (hd : d ∉ N++E)
    (u v : V → F) :
    let C := border M t d u v
    Represents A rs B N (t::D) (d::E) C (extendK C K t d E) := by
  apply insert (unit M t d u v) (fun he => hd (List.mem_append.mpr (.inr he)))
  apply replace h
  intro x hx y hy
  exact recover _ _ _ (fun e => ht (e ▸ hx)) (fun e => hd (e ▸ hy))

def external (H : V → Bool) (M : V → V → F) (g x : V) :=
  if H x then 0 else M x g

def alpha (mask : V → Bool) (M : V → V → F) (r g y : V) :=
  if mask y then M r y / M r g else 0

/-- Column bud attaches using the old receiving column. Row bud is its
transpose. The same unextended matrix M is represented in both cases. -/
def create (row : Bool) (H mask : V → Bool) (M : V → V → F) (r g t d : V) :=
  if row then
    border M t d (alpha mask (ParityProjection.turn M) r g) (external H (ParityProjection.turn M) g)
  else border M t d (external H M g) (alpha mask M r g)

theorem create_ok (h : Represents A rs B N D E M K) (ht : t ∉ B++D) (hd : d ∉ N++E)
    (row : Bool) (H mask : V → Bool) (r g : V) :
    let C := create row H mask M r g t d
    Represents A rs B N (t::D) (d::E) C (extendK C K t d E) := by
  cases row <;> exact grow h ht hd _ _

theorem transpose (H mask : V → Bool) (M : V → V → F) (r g t d x y : V) :
    create true H mask M r g t d x y =
    create false H mask (ParityProjection.turn M) r g d t y x := by
  simp only [create,↓reduceIte,Bool.false_eq_true,border,ParityProjection.turn]
  grind

variable {H : V → Bool} {r g x y : V}

theorem clears_entry {mask : V → Bool} (hp : M r g ≠ 0) (hm : mask g = true)
    (ho : H x = false) (hx : x ≠ t) (hg : g ≠ d) :
    create false H mask M r g t d x g = 0 ∧ create false H mask M r g t d t g = 1 := by
  simp only [create,Bool.false_eq_true,↓reduceIte,border,if_neg hx,if_neg hg,alpha,
    external,hm,ho,Field.div_eq_mul_inv,Field.mul_inv_cancel hp]
  grind

variable {P : Type} [IntModule P] [DecidableEq P]
variable {Q : V → V → P} {a : V → P}
def maskEq (H : V → Bool) (Q : V → V → P) (a : V → P) (r y : V) :=
  H y && decide (Q r y = a r + a y)

open ParityEntrance in
theorem crossing (ho : H x = false) (hi : H y = true) (hx : x ≠ t) (hy : y ≠ d) :
    create false H (maskEq H Q a r) M r g t d x y = partialStep Q a M r g x y := by
  simp only [create,Bool.false_eq_true,↓reduceIte,border,if_neg hx,if_neg hy,
    external,alpha,maskEq,ho,hi,Bool.true_and,decide_eq_true_eq,partialStep,schur]
  split <;> grind

open ParityEntrance in
theorem selected [LE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P]
    [OrderedAdd P] (h : Represents A rs B N D E M K)
    (ht : t ∉ B++D) (hd : d ∉ N++E)
    {b c : V} (hb : H b = true) (hc : H c = true) (hf : Feasible Q a M)
    (pb : pivot Q a M r b) (pc : pivot Q a M r c) (flags : V → ParityForecast.Cell F V) :
    let g := select flags b c
    let C := create false H (maskEq H Q a r) M r g t d
    Represents A rs B N (t::D) (d::E) C (extendK C K t d E) ∧
    (∀ i ∈ B++D, H i = false → g ∈ N++E → C i g = 0 ∧ C t g = 1) ∧
    ∀ i ∈ B++D, H i = false → ∀ j ∈ N++E, H j = true → Rect Q r g i j →
      tight Q a C i j = schur (tight Q a M) r g i j := by
  intro g C
  have choice : g = b ∨ g = c := by unfold g select; grind
  have hg : H g = true := by grind
  have pg : pivot Q a M r g := choice.elim (fun eq => eq.symm ▸ pb) (fun eq => eq.symm ▸ pc)
  refine ⟨create_ok h ht hd _ _ _ _ _,?_,?_⟩
  · intro i hi ho he
    have hm : maskEq H Q a r g = true := by simp [maskEq,hg,pg.1]
    exact clears_entry pg.2 hm ho (fun eq => ht (eq ▸ hi)) (fun eq => hd (eq ▸ he))
  · intro i hi ho j hj hj' hr
    have e : C i j = partialStep Q a M r g i j :=
      crossing ho hj' (fun eq => ht (eq ▸ hi)) (fun eq => hd (eq ▸ hj))
    rw [← (exchange hf hr pg).2,tight,tight,e]

#print axioms reduce_mv
#print axioms reduce_sch
#print axioms enlarge_free
#print axioms restrict_aug
#print axioms solve_aug
#print axioms shrink_free
#print axioms expand
#print axioms insert
#print axioms replace
#print axioms permute
#print axioms unit
#print axioms recover
#print axioms grow
#print axioms create_ok
#print axioms transpose
#print axioms clears_entry
#print axioms crossing
#print axioms selected
end ParityInsert
