import ParityFree

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
# Terminal representation and the exchange kernel
The original rows R need not share a type with the labels V of the real and
dummy vertices. The input to this proof is a terminal table and a solution
of the dummy system for each outside real column. This one solution matrix
is independent of the alternative basis. The conclusion is injectivity of
every exchange block associated with an independent alternative.
-/
namespace ParityBridge
open Lean.Grind ParityRank
variable {V R F : Type} [Field F]

def lin (xs : List V) (f : V → F) := (xs.map f).sum
def mv (A : R → V → F) (xs : List V) (b : V → F) (i : R) :=
  lin xs (fun x => A i x * b x)

theorem cons_lin (x : V) (xs : List V) (f : V → F) :
    lin (x::xs) f = f x + lin xs f := rfl

theorem congr_lin {f g : V → F} (xs : List V) (h : ∀ x ∈ xs, f x = g x) :
    lin xs f = lin xs g := by
  unfold lin
  rw [List.map_congr_left h]

theorem zero_lin (xs : List V) (f : V → F) (h : ∀ x ∈ xs, f x = 0) :
    lin xs f = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [cons_lin, h _ List.mem_cons_self, ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]
    grind

theorem lin_append (xs ys : List V) (f : V → F) :
    lin (xs ++ ys) f = lin xs f + lin ys f := by
  induction xs with
  | nil => simp only [lin,List.nil_append,List.map_nil,List.sum_nil]; grind
  | cons x xs ih =>
    rw [List.cons_append,cons_lin,cons_lin,ih]
    grind

theorem lin_perm (f : V → F) {xs ys : List V} (hp : xs.Perm ys) :
    lin xs f = lin ys f := by
  induction hp with
  | nil => rfl
  | cons x _ ih => rw [cons_lin,cons_lin,ih]
  | swap x y xs => simp only [cons_lin]; grind
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem lin_add (xs : List V) (f g : V → F) :
    lin xs (fun x => f x + g x) = lin xs f + lin xs g := by
  induction xs with
  | nil => simp only [lin,List.map_nil,List.sum_nil]; grind
  | cons x xs ih => simp only [cons_lin,ih]; grind

theorem lin_left (xs : List V) (f : V → F) (a : F) :
    lin xs (fun x => a*f x) = a*lin xs f := by
  induction xs with
  | nil => simp only [lin,List.map_nil,List.sum_nil]; grind
  | cons x xs ih => simp only [cons_lin,ih]; grind

theorem lin_right (xs : List V) (f : V → F) (a : F) :
    lin xs (fun x => f x*a) = lin xs f*a := by
  induction xs with
  | nil => simp only [lin,List.map_nil,List.sum_nil]; grind
  | cons x xs ih => simp only [cons_lin,ih]; grind

theorem swap_lin (xs : List V) (ys : List R) (g : V → R → F) :
    lin xs (fun x => lin ys (g x)) = lin ys (fun y => lin xs (fun x => g x y)) := by
  induction xs with
  | nil =>
    change (0:F) = lin ys (fun _ => 0)
    exact (zero_lin _ _ (by intros; rfl)).symm
  | cons x xs ih =>
    simp only [cons_lin, ih, lin_add]

theorem mv_comp (A : R → V → F) (G : V → V → F)
    (xs ys : List V) (b : V → F) (i : R) :
    mv (fun r y => mv A xs (fun x => G x y) r) ys b i =
      mv A xs (mv G ys b) i := by
  unfold mv
  simp only [←lin_right, ←lin_left]
  rw [swap_lin]
  apply congr_lin
  intro x _
  apply congr_lin
  intro y _
  grind

theorem mv_add (A : R → V → F) (xs : List V) (b c : V → F) (i : R) :
    mv A xs (fun x => b x + c x) i = mv A xs b i + mv A xs c i := by
  unfold mv
  rw [← lin_add]
  exact congr_lin _ (by intros; grind)

theorem mv_split (A : R → V → F) (xs ys : List V) (b : V → F) (i : R) :
    mv A (xs++ys) b i = mv A xs b i + mv A ys b i := lin_append xs ys _

def independent (A : R → V → F) (rs : List R) (xs : List V) : Prop :=
  ∀ b : V → F, (∀ i ∈ rs, mv A xs b i = 0) → ∀ x ∈ xs, b x = 0

def Basis (A : R → V → F) (rs : List R) (xs : List V) : Prop :=
  xs.length = rs.length ∧ xs.Nodup ∧ independent A rs xs

def sch (M K : V → V → F) (D : List V) (x y : V) :=
  M x y - mv M D (fun d => K d y) x

/-- The three representation checks. M is the extended matrix. K solves
    the dummy row system and sch is the resulting real part of the Schur
    complement. The final equation is tested on the original input A. -/
structure Represents (A : R → V → F) (rs : List R) (B N D E : List V)
    (M K : V → V → F) : Prop where
  pivot : Free M D E
  solve : ∀ x ∈ D, ∀ y ∈ N, mv M E (fun d => K d y) x = M x y
  real : ∀ i ∈ rs, ∀ y ∈ N, mv A B (fun x => sch M K E x y) i = A i y

theorem mv_sch (M K : V → V → F) (E ys : List V) (b : V → F) (x : V) :
    mv (sch M K E) ys b x = mv M ys b x - mv M E (mv K ys b) x := by
  rw [← mv_comp]
  simp only [mv,sch]
  induction ys with
  | nil => simp only [lin,List.map_nil,List.sum_nil]; grind
  | cons y ys ih => simp only [cons_lin,ih]; grind

variable {A : R → V → F} {rs : List R} {B N D E : List V} {M K : V → V → F}

theorem eliminate (rep : Represents A rs B N D E M K)
    (X Y : List V) (hy : Y ⊆ N) (b : V → F)
    (hk : ∀ x ∈ X++D, dot M (Y++E) b x = 0) :
    (∀ e ∈ E, mv K Y b e + b e = 0) ∧
    (∀ x ∈ X, mv (sch M K E) Y b x = 0) := by
  have hz (x : V) (hx : x ∈ X++D) :
      mv M Y b x + mv M E b x = 0 := (mv_split M Y E b x).symm.trans (hk x hx)
  have hcombine (x : V) (hx : x ∈ D) :
      mv M E (mv K Y b) x = mv M Y b x := by
    rw [← mv_comp]
    apply congr_lin
    intro y h
    simp only [rep.solve x hx y (hy h)]
  have he : ∀ e ∈ E, mv K Y b e + b e = 0 := by
    apply rep.pivot (fun e => mv K Y b e + b e)
    intro x hx
    change mv M E _ x = 0
    rw [mv_add, hcombine x hx]
    exact hz x (List.mem_append.mpr (.inr hx))
  refine ⟨he, ?_⟩
  intro x hx
  have t := hz x (List.mem_append.mpr (.inl hx))
  have z : mv M E (fun e => mv K Y b e + b e) x = 0 := by
    apply zero_lin
    intro e he'
    simp only [he e he']
    grind
  rw [mv_add] at z
  rw [mv_sch]
  grind

theorem original_combination (rep : Represents A rs B N D E M K)
    (Y : List V) (hy : Y ⊆ N) (b : V → F) (i : R) (hi : i ∈ rs) :
    mv A B (mv (sch M K E) Y b) i = mv A Y b i := by
  rw [← mv_comp]
  apply congr_lin
  intro y h
  simp only [rep.real i hi y (hy h)]

theorem mv_neg (A : R → V → F) (xs : List V) (g : V → F) (i : R) :
    mv A xs (fun y => -(g y)) i = -mv A xs g i := by
  unfold mv
  induction xs with
  | nil => simp only [lin,List.map_nil,List.sum_nil]; grind
  | cons x xs ih => simp only [cons_lin,ih]; grind

theorem mv_congr (A : R → V → F) (xs : List V) (i : R) {b c : V → F}
    (h : ∀ x ∈ xs, b x = c x) : mv A xs b i = mv A xs c i := by
  apply congr_lin
  intro x hx
  rw [h _ hx]

theorem no_overlap {xs ys : List V} (hn : (xs++ys).Nodup) {y : V} (h : y ∈ ys) :
    y ∉ xs := fun g => (List.nodup_append.mp hn).2.2 y g y h rfl

/-- With a common block H and exchanged-in columns Y, a combination of Y
    represented by just H vanishes coefficientwise. -/
theorem independent_cancel [DecidableEq V] (H Y : List V)
    (orig : Basis A rs (H++Y)) (b g : V → F)
    (relation : ∀ i ∈ rs, mv A H g i = mv A Y b i) :
    ∀ y ∈ Y, b y = 0 := by
  let w : V → F := fun x => if x ∈ H then -g x else b x
  have Hpart (x) (h : x ∈ H) : w x = -g x := by simp [w,h]
  have Ypart (y) (h : y ∈ Y) : w y = b y := by
    simp [w,no_overlap orig.2.1 h]
  have zero : ∀ i ∈ rs, mv A (H++Y) w i = 0 := by
    intro i hi
    rw [mv_split, mv_congr A H i (c:=fun x => -g x) Hpart,
      mv_congr A Y i Ypart, mv_neg, relation i hi]
    grind
  intro y hy
  exact (Ypart y hy).symm.trans (orig.2.2 w zero y (List.mem_append.mpr (.inr hy)))

/-- No assumption of an invertible exchange minor. We need only a single
    terminal representation and an independent alternative of original columns. -/
theorem exchange_free [DecidableEq V] (rep : Represents A rs B N D E M K)
    (H X Y : List V) (split : B.Perm (H ++ X)) (hy : Y ⊆ N)
    (alt : Basis A rs (H++Y)) : Free M (X++D) (Y++E) := by
  intro b hk
  obtain ⟨he,hx⟩ := eliminate rep X Y hy b hk
  let g := mv (sch M K E) Y b
  have common : ∀ i ∈ rs, mv A H g i = mv A Y b i := by
    intro i hi
    have step : mv A B g i = mv A (H++X) g i :=
      lin_perm (fun x => A i x * g x) split
    have hx' : mv A X g i = 0 := by
      apply zero_lin
      intro x h
      have hzero : g x = 0 := hx x h
      rw [hzero]
      grind
    rw [mv_split,hx'] at step
    have eq : mv A B g i = mv A Y b i := original_combination rep Y hy b i hi
    grind
  have by0 := independent_cancel H Y alt b g common
  intro z hz
  rcases List.mem_append.mp hz with hy'|he'
  · exact by0 _ hy'
  · have hz0 : mv K Y b z = 0 := by
      apply zero_lin
      intro y hy'
      rw [by0 _ hy']
      grind
    have eq := he z he'
    grind

#print axioms cons_lin
#print axioms congr_lin
#print axioms zero_lin
#print axioms lin_append
#print axioms lin_perm
#print axioms lin_add
#print axioms lin_left
#print axioms lin_right
#print axioms swap_lin
#print axioms mv_comp
#print axioms mv_add
#print axioms mv_split
#print axioms mv_sch
#print axioms eliminate
#print axioms original_combination
#print axioms mv_neg
#print axioms mv_congr
#print axioms no_overlap
#print axioms independent_cancel
#print axioms exchange_free
end ParityBridge
