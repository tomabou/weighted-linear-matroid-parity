import ParityAgenda
import ParityPeel

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace ParityPivotDual
open Lean.Grind ParityRank ParityBridge ParityInsertAug ParityOptimal ParityBud
variable {V F K P : Type} [Field F] {A M G : V → V → F} {X Y Z H L T : List V}
  {i j : V} {D : ParityBR.Graph V} {E : V → V → Prop}

theorem replace_free [DecidableEq V] (a : Basis A X Y)
    (eq : ∀ u ∈ X, A u j = dot A Y (fun z => G z j) u)
    (hi : i ∈ Y) (ne : G i j ≠ 0) : Free A X (j::Y.erase i) := by
  intro v hv t ht
  have aux : ∀ u ∈ X, dot A Y (fun z => v j * G z j - (-1) * zeroAt i v z) u = 0 := by
    intro u hu
    have h := hv u hu
    rw [dot_cons] at h
    rw [dot_sub A u Y (fun z => G z j) (zeroAt i v) (v j) (-1),dot_zeroAt A u Y a.2.1,←eq u hu]
    grind
  have h := a.2.2 _ aux i hi
  simp only [zeroAt,if_true] at h
  have vj : v j = 0 := by
    have := Field.mul_inv_cancel ne
    grind
  rcases List.mem_cons.mp ht with e|e
  · exact e ▸ vj
  · apply free_erase A X Y a.2.1 a.2.2 i v _ t e
    intro u hu
    have := hv u hu
    rw [dot_cons,vj] at this
    grind

variable [IntModule P]
theorem diagonal (s : K → V → Bool) (q : K → P) (ks : List K) (i : V) :
    sep s q ks i i = 0 := by
  induction ks with
  | nil => rfl
  | cons k ks ih => rw [sep,if_pos rfl,ih]; grind

variable [LE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem term (A : V → V → F) (X Z : List V) (Q : V → V → P) (h g : V → P)
    (ne : minor A X Z ≠ 0)
    (ok : ∀ x ∈ X, ∀ z ∈ Z, A x z ≠ 0 → Q x z ≤ h x + g z) :
    ∃ es, (ends es).Perm (X++Z) ∧ cost Q es ≤ price h X + price g Z := by
  induction X generalizing Z with
  | nil =>
    cases Z with
    | nil => exact ⟨[],.refl _,by change (0:P) ≤ 0 + 0; grind⟩
    | cons z zs => simp [minor] at ne
  | cons x xs ih =>
    rw [minor] at ne
    obtain ⟨z,rest,hp,he,hn⟩ := expand_term _ _ _ _ ne
    rw [List.nil_append] at hp
    have u := ok x List.mem_cons_self z (hp.mem_iff.mpr List.mem_cons_self) he
    obtain ⟨es,hp',b⟩ := ih _ hn (fun i hi j hj =>
      ok i (List.mem_cons_of_mem _ hi) j (hp.mem_iff.mpr (List.mem_cons_of_mem _ hj)))
    have step : (z::ends es).Perm (xs++z::rest) := (hp'.cons z).trans List.perm_middle.symm
    refine ⟨(x,z)::es,(step.trans (hp.symm.append_left xs)).cons x,?_⟩
    rw [price_perm g hp,cost]
    change _ ≤ h x + price h xs + (g z + price g rest)
    grind

variable [DecidableEq V] (d : ParityTight.Dual D E K P)

def col (X : List V) (h : V → P) (i : V) := if i ∈ X then -h i else h i

theorem feasible (nx : X.Nodup) (a : Basis (column X M) X Y)
    (eq : Product X Y T M G)
    (support : ∀ x ∈ X, ∀ z ∈ Y++T, z ∉ X → M x z ≠ 0 → E x z)
    (bal : price d.h X + price (col X d.h) Y = 0)
    (ev : ∀ k ∈ d.cs, 0 < d.q k → pop (d.S k) (X++Y) % 2 = 0)
    (hi : i ∈ Y) (hj : j ∈ T) (fresh : j ∉ Y) (ne : G i j ≠ 0) :
    sep d.S d.q d.cs i j ≤ -col X d.h i + col X d.h j := by
  have perm := List.perm_cons_erase hi
  have nd : (j::Y.erase i).Nodup := List.nodup_cons.mpr
    ⟨fun e => fresh (List.mem_of_mem_erase e),a.2.1.erase _⟩
  have sz : X.length = (j::Y.erase i).length := a.1.symm.trans perm.length_eq
  have free := replace_free (G:=G) a (fun u hu => eq u hu j hj) hi ne
  have hn := free_minor _ _ _ nx nd sz free
  have ok : ∀ x ∈ X, ∀ z ∈ j::Y.erase i, column X M x z ≠ 0 →
      sep d.S d.q d.cs x z ≤ d.h x + col X d.h z := by
    intro x hx z hz nz
    by_cases h : z ∈ X
    · have e : z = x := by
        apply Classical.byContradiction
        intro e
        simp [column,h,e] at nz
      subst z
      rw [diagonal,col,if_pos hx]
      grind
    · have hz' : z ∈ Y++T := by
        rcases List.mem_cons.mp hz with e|e
        · exact List.mem_append.mpr (.inr (e ▸ hj))
        · exact List.mem_append.mpr (.inl (List.mem_of_mem_erase e))
      rw [col,if_neg h]
      rw [column,if_neg h] at nz
      exact d.feasible _ _ (support _ hx _ hz' h nz)
  obtain ⟨es,p,c⟩ := term _ _ _ _ _ _ hn ok
  have pr : (ends ((i,i)::es)).Perm (i::j::(X++Y)) := by
    have s : (ends es).Perm (j::(X++Y.erase i)) := p.trans List.perm_middle
    have t : (i::(X++Y.erase i)).Perm (X++Y) :=
      List.perm_middle.symm.trans (perm.symm.append_left X)
    exact (((s.cons i).trans (List.Perm.swap _ _ _)).trans (t.cons j)).cons i
  have lower := cost_floor pr d.nonneg ev
  rw [cost,diagonal] at lower
  rw [price_perm _ perm] at bal
  change price d.h X + (col X d.h i + price (col X d.h) (Y.erase i)) = 0 at bal
  change _ ≤ price d.h X + (col X d.h j + price (col X d.h) (Y.erase i)) at c
  grind

omit [LE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem cancel (h : V → P) (a : H ⊆ X) :
    price h H + price (col X h) H = 0 := by
  induction H with
  | nil => change (0:P)+0=0; grind
  | cons v vs ih =>
    have b := ih (fun _ hi => a (List.mem_cons_of_mem _ hi))
    change h v + price h vs + (col X h v + price (col X h) vs) = 0
    rw [col,if_pos (a List.mem_cons_self)]
    grind

omit [LE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem outside (h : V → P) (a : ∀ z ∈ Z, z ∉ X) :
    price (col X h) Z = price h Z := by
  induction Z with
  | nil => rfl
  | cons v vs ih =>
    have b := ih (fun _ hi => a _ (List.mem_cons_of_mem _ hi))
    change col X h v + price (col X h) vs = h v + price h vs
    rw [col,if_neg (a v List.mem_cons_self),b]

theorem pivot (a : X.Perm (H++L)) (b : Y.Perm (H++Z)) (nx : X.Nodup)
    (ny : Y.Nodup) (size : L.length = Z.length) (fresh : ∀ z ∈ Z, z ∉ X)
    (reg : Free M L Z) (eq : Product X Y T M G)
    (support : ∀ x ∈ X, ∀ z ∈ Y++T, z ∉ X → M x z ≠ 0 → E x z)
    {W : List V} (p : W.Perm (L++Z)) (bal : price d.h W = 0)
    (ev : ∀ k ∈ d.cs, 0 < d.q k → pop (d.S k) W % 2 = 0)
    (hi : i ∈ Y) (hj : j ∈ T) (out : j ∉ Y) (ne : G i j ≠ 0) :
    sep d.S d.q d.cs i j ≤ -col X d.h i + col X d.h j := by
  apply feasible d nx (ParityPeel.chart_basis a b nx ny size fresh reg) eq support _ _ hi hj out ne
  · rw [price_perm _ a,price_perm _ b,price_append,price_append,outside _ fresh]
    rw [price_perm _ p,price_append] at bal
    have hc := cancel (X:=X) (H:=H) d.h (fun _ hz => a.mem_iff.mpr (List.mem_append.mpr (.inl hz)))
    grind
  · intro k hk pos
    have h := ev k hk pos
    rw [pop_perm _ p,pop_append] at h
    rw [pop_append,pop_perm _ a,pop_perm _ b,pop_append,pop_append]
    omega

#print axioms replace_free
#print axioms diagonal
#print axioms term
#print axioms feasible
#print axioms cancel
#print axioms outside
#print axioms pivot
end ParityPivotDual
