import ParityImmMatrix
import ParityImmPath
import ParityTight

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! A zero-priced new cut contains exactly a fresh tip and one
ordinary pair. The old charges and every real price are unchanged. -/
namespace ImmDual
open Lean.Grind ParityBud ParityTight ImmMatrix ParityNonzero
variable {F Q : Type} [Field F] [IntModule Q]
  {M : Nat → Nat → F} {B N : List Nat} {r g a t d i j : Nat}
  {h q : Nat → Q} {S : Nat → Nat → Bool} {cs : List Nat}

def inside (t g a i : Nat) := decide (i = t ∨ i = g ∨ i = a)
def sets (S : Nat → Nat → Bool) (t g a k : Nat) :=
  if k = g/2 then inside t g a else S k
def prices (q : Nat → Q) (g k : Nat) := if k = g/2 then 0 else q k
def height (h : Nat → Q) (t d g i : Nat) :=
  if i = t then - h g else if i = d then h g else h i

structure Info (S : Nat → Nat → Bool) (cs : List Nat) (h : Nat → Q)
    (t d g a : Nat) (B N : List Nat) : Prop where
  nd : [d,t,g,a].Nodup
  off : ∀ k ∈ cs, ∀ i ∈ [t,d,g,a], S k i = false
  same : h g = h a
  fresh : g/2 ∉ cs
  newT : t ∉ B ++ N
  newD : d ∉ B ++ N

theorem extend (q : Nat → Q) (S : Nat → Nat → Bool) (cs : List Nat)
    (t g a i j : Nat) (fr : g/2 ∉ cs) :
    sep (sets S t g a) (prices q g) (g/2 :: cs) i j = sep S q cs i j := by
  have aux : sep (sets S t g a) (prices q g) cs i j = sep S q cs i j := by
    induction cs with
    | nil => rfl
    | cons k ks ih =>
      have ne : k ≠ g/2 := by grind
      rw [sep,sep,ih (by grind)]
      simp only [sets,prices,if_neg ne]
  rw [sep,aux]
  simp [prices]
  <;> grind

theorem same_cut (q : Nat → Q) (S : Nat → Nat → Bool) (cs : List Nat)
    (i j k : Nat) (same : ∀ c ∈ cs, S c j = S c k) :
    sep S q cs i j = sep S q cs i k := by
  induction cs with
  | nil => rfl
  | cons x xs ih =>
    rw [sep,sep,same _ List.mem_cons_self,ih (fun _ m => same _ (List.mem_cons_of_mem _ m))]

variable (b : Data M B N r g a t d) (p : Info S cs h t d g a B N)

include p in
theorem real (x : Nat) (m : x ∈ B ++ N) :
    height h t d g x = h x := by
  have := p.newT
  have := p.newD
  unfold height
  split <;> grind

include p in
theorem copy (q : Nat → Q) (i : Nat) {x : Nat} (m : x ∈ [g,a,d]) :
    sep S q cs i x = sep S q cs i g ∧ height h t d g x = h g := by
  constructor
  · exact same_cut _ _ _ _ _ _ (fun k hk =>
      (p.off k hk x (by simp at m ⊢; grind)).trans (p.off k hk g (by simp)).symm)
  · have nd := p.nd
    have eq := p.same
    simp at nd m
    unfold height
    grind

include p in
theorem cross (q : Nat → Q) {x : Nat} (m : x ∈ [g,a,d]) :
    sep S q cs t x = height h t d g t + height h t d g x := by
  rw [(copy p q t m).1,(copy p q t m).2]
  have z : sep S q cs t g = 0 := by
    have off := p.off
    clear p
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      rw [sep,off c List.mem_cons_self _ (by simp),off c List.mem_cons_self _ (by simp)]
      rw [ih (fun k m => off k (List.mem_cons_of_mem _ m))]
      simp <;> grind
  rw [z,height,if_pos rfl]
  grind

variable [LE Q]
include b p in
theorem feasible (df : ∀ i j, M i j ≠ 0 → sep S q cs i j ≤ h i + h j)
    (i j : Nat) (nz : L M r g a t d i j ≠ 0) [Std.IsLinearOrder Q] :
    sep S q cs i j ≤ height h t d g i + height h t d g j := by
  by_cases f : i = t
  · subst i
    rw [cross p q (by simpa using (tip_iff b).mp nz : j ∈ [g,a,d])]
    exact Std.le_refl _
  have hi := (List.mem_cons.mp (support b _ _ nz).1).resolve_left f
  rw [real p i (List.mem_append.mpr (.inl hi))]
  have useG (m : j ∈ [g,a,d]) (n : M i g ≠ 0) :
      sep S q cs i j ≤ h i + height h t d g j := by
    rw [(copy p q i m).1,(copy p q i m).2]
    exact df _ _ n
  by_cases y : j = d
  · subst j
    rw [bud f] at nz
    exact useG (by simp) nz
  rcases old b f y nz with n|⟨e,n⟩
  · rw [real p j (List.mem_append.mpr (.inr (b.support _ _ n).2))]
    exact df _ _ n
  · exact useG (by simp [e]) n

variable [LT Q] [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q]
def graph (E : Nat → Nat → Prop) (S : Nat → Nat → Bool) (q : Nat → Q)
    (cs : List Nat) (h : Nat → Q) (t d g : Nat) : ParityBR.Graph Nat where
  edge i j := E i j ∧ sep S q cs i j = height h t d g i + height h t d g j
  pos c := ∃ k ∈ cs, 0 < q k ∧ c = (fun i => S k i = true)

variable {E : Nat → Nat → Prop}

include b p in
def dual (eq : ∀ i j, E i j ↔ edge (L M r g a t d) (t::B) (d::N) i j)
    (df : ∀ i j, M i j ≠ 0 → sep S q cs i j ≤ h i + h j)
    (nn : ∀ k ∈ cs, 0 ≤ q k) :
    Dual (graph E S q cs h t d g) E Nat Q where
  h := height h t d g
  S := sets S t g a
  q := prices q g
  cs := g/2 :: cs
  nonneg := by
    intro k hk
    rcases List.mem_cons.mp hk with rfl|hk
    · simp [prices] <;> grind
    · have ne : k ≠ g/2 := fun e => p.fresh (e ▸ hk)
      rw [prices,if_neg ne]
      exact nn k hk
  feasible := by
    intro x y e
    rw [extend _ _ _ _ _ _ _ _ p.fresh]
    rcases (eq x y).mp e with ⟨_,_,n⟩|⟨_,_,n⟩
    · exact feasible b p df _ _ n
    · rw [sep_symm,AddCommMonoid.add_comm]
      exact feasible b p df _ _ n
  edge := by
    intro i j
    rw [extend _ _ _ _ _ _ _ _ p.fresh]
    rfl
  pos := by
    intro c
    constructor
    · rintro ⟨k,hk,pos,e⟩
      have ne : k ≠ g/2 := fun e => p.fresh (e ▸ hk)
      exact ⟨k,List.mem_cons_of_mem _ hk,by rwa [prices,if_neg ne],by simpa only [sets,if_neg ne]⟩
    · rintro ⟨k,hk,pos,e⟩
      have ne : k ≠ g/2 := by intro f; rw [prices,if_pos f] at pos; grind
      exact ⟨k,(List.mem_cons.mp hk).resolve_left ne,by rwa [prices,if_neg ne] at pos,
        by simpa only [sets,if_neg ne] using e⟩

omit [LE Q] [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q] in
theorem rev (S : Nat → Nat → Bool) (q : Nat → Q) (cs : List Nat) (h : Nat → Q)
    (t d g : Nat) (sym : ∀ x y, E x y → E y x) (i j : Nat)
    (e : (graph E S q cs h t d g).edge i j) : (graph E S q cs h t d g).edge j i := by
  refine ⟨sym i j e.1,?_⟩
  rw [sep_symm,AddCommMonoid.add_comm]
  exact e.2

include b p in
omit [LE Q] [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q] in
theorem paths (q : Nat → Q)
    (eq : ∀ i j, E i j ↔ edge (L M r g a t d) (t::B) (d::N) i j) :
    let G := graph E S q cs h t d g
    G.edge t d ∧ G.edge t g ∧ G.edge t a ∧ ImmPath.Paths G t d g a := by
  let G := graph E S q cs h t d g
  have f (j : Nat) (m : j ∈ [g,a,d]) (y : j ∈ d::N) (n : L M r g a t d t j ≠ 0) :
      G.edge t j :=
    ⟨(eq _ _).mpr (.inl ⟨List.mem_cons_self,y,n⟩),cross p q m⟩
  have sym : ∀ i j, E i j → E j i := by
    intro i j a
    exact (eq _ _).mpr ((eq _ _).mp a).symm
  have tg := f g (by simp) (List.mem_cons_of_mem _ b.left) (ImmMatrix.tg b)
  have ta := f a (by simp) (List.mem_cons_of_mem _ b.right) (ImmMatrix.ta b)
  refine ⟨f _ (by simp) List.mem_cons_self (pivot _ _ _ _ _ _),tg,ta,
    ImmPath.certify p.nd tg (rev _ _ _ _ _ _ _ sym _ _ tg) ta (rev _ _ _ _ _ _ _ sym _ _ ta) ?_⟩
  rintro _ ⟨k,hk,_,rfl⟩ i hi e
  exact Bool.false_ne_true ((p.off k hk i (by simp at hi ⊢; grind)).symm.trans e)

#print axioms extend
#print axioms same_cut
#print axioms real
#print axioms copy
#print axioms cross
#print axioms feasible
#print axioms rev
#print axioms paths
end ImmDual
