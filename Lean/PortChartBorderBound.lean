import ForestDirectLedger

/-! Signed cut-price feasibility for the actual masked border insertion.
Only nonzero old entries that cross the mask need to have disjoint paid
cut supports. No endpoint is required to have zero depth except the two
new axes. The reversed orientation is obtained by transposition. -/
namespace PortChart.Exit.Border
open Lean.Grind ParityInsert ParityBud ParityShieldPort ParityProgressWitness
variable {J Q F : Type} [IntModule Q] [LE Q] [LT Q] [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q]
    {S : J → Nat → Bool} {cs : List J} {q : J → Q} {p p' : Nat → Q}
    {i j t b r g : Nat} {H : Nat → Bool} [Field F] {M : Nat → Nat → F}

omit [LE Q] [LT Q] [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q] in
theorem disjoint (off : ∀ k∈cs,S k i=true→S k j=true→q k=0) :
    sep S q cs i j=depth S q cs i+depth S q cs j := by
  induction cs with
  | nil => simp only [sep,depth];grind
  | cons k ks ih =>
    rw [sep,depth,depth,ih (fun l m => off _ (List.mem_cons_of_mem _ m))]
    have z := off k List.mem_cons_self
    cases a : S k i <;> cases b : S k j <;>
      simp only [a,b,Bool.false_eq_true,Bool.true_eq_false,↓reduceIte] at z ⊢ <;> grind

theorem ceiling (nn : ∀ k∈cs,0≤q k) :
    sep S q cs i j≤depth S q cs i+depth S q cs j := by
  induction cs with
  | nil => simp only [sep,depth];grind
  | cons k ks ih =>
    rw [sep,depth,depth]
    have a := ih (fun l m => nn _ (List.mem_cons_of_mem _ m))
    have v := nn k List.mem_cons_self
    cases u : S k i <;> cases v : S k j <;>
      simp only [Bool.false_eq_true,Bool.true_eq_false,↓reduceIte] <;> grind

theorem feasible (nn : ∀ k∈cs,0≤q k)
    (valid : 0≤height S cs p q i+height S cs p q j) :
    sep S q cs i j≤p i+p j := by
  unfold height at valid
  have z := ceiling (S:=S) (i:=i) (j:=j) nn
  grind

structure Input (M : Nat → Nat → F) (H : Nat → Bool) (r g t b : Nat)
    (S : J → Nat → Bool) (q : J → Q) (cs : List J) (p p' : Nat → Q) : Prop where
  nn : ∀ k∈cs,0≤q k
  df : ∀ i j,M i j≠0→sep S q cs i j≤p i+p j
  fixed : ∀ i j,M i j≠0→p' i=p i ∧ p' j=p j
  apart : ∀ i j,M i j≠0→H i≠H j→∀ k∈cs,S k i=true→S k j=true→q k=0
  outside : H r=false
  inside : H g=true
  tie : height S cs p q r+height S cs p q g=0
  tip : height S cs p' q t=height S cs p q r
  bud : height S cs p' q b=height S cs p q g

namespace Input
variable (z : Input M H r g t b S q cs p p')
include z

theorem left (m : external H M g i≠0) :
    0≤height S cs p' q i+height S cs p q g := by
  have out : H i=false := by cases e : H i <;> simp [external,e] at m ⊢
  have nz : M i g≠0 := by simpa only [external,out,Bool.false_eq_true,↓reduceIte] using m
  have d := z.df _ _ nz
  rw [disjoint (z.apart _ _ nz (by rw [z.inside,out];decide))] at d
  unfold height
  rw [(z.fixed _ _ nz).1]
  grind

theorem right (m : alpha H M r g j≠0) :
    0≤height S cs p q r+height S cs p' q j := by
  have inn : H j=true := by cases e : H j <;> simp [alpha,e] at m ⊢
  have nz : M r j≠0 := by
    intro he
    simp only [alpha,inn,↓reduceIte,he,Field.div_eq_mul_inv] at m
    grind
  have d := z.df _ _ nz
  rw [disjoint (z.apart _ _ nz (by rw [z.outside,inn];decide))] at d
  unfold height
  rw [(z.fixed _ _ nz).2]
  grind

theorem normal (nz : create false H H M r g t b i j ≠ 0) :
    sep S q cs i j≤p' i+p' j := by
  simp only [create,Bool.false_eq_true,↓reduceIte,border] at nz
  by_cases ht : i=t
  · subst i
    rw [ite_eq_left rfl] at nz
    apply feasible z.nn
    rw [z.tip]
    by_cases hb : j=b
    · rw [hb,z.bud,z.tie];exact Std.le_refl _
    rw [ite_eq_right hb] at nz
    exact z.right nz
  rw [ite_eq_right ht] at nz
  by_cases hb : j=b
  · rw [ite_eq_left hb] at nz
    apply feasible z.nn
    rw [hb,z.bud]; exact z.left nz
  rw [ite_eq_right hb] at nz
  by_cases m : M i j≠0
  · rw [(z.fixed _ _ m).1,(z.fixed _ _ m).2]
    exact z.df _ _ m
  have x := z.left (i:=i) (by intro h; rw [h] at nz;grind)
  have y := z.right (j:=j) (by intro h; rw [h] at nz;grind)
  apply feasible z.nn
  have a := z.tie
  grind

omit [LT Q] [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q] in
theorem transpose : Input (ParityProjection.turn M) H r g t b S q cs p p' := by
  refine ⟨z.nn,?_,?_,?_,z.outside,z.inside,z.tie,z.tip,z.bud⟩
  · intro i j nz
    rw [ParityTight.sep_symm,AddCommMonoid.add_comm]
    exact z.df _ _ nz
  · exact fun i j nz => (z.fixed j i nz).symm
  exact fun i j nz ne k m a b => z.apart j i nz ne.symm k m b a

theorem reversed (nz : create true H H M r g b t i j ≠ 0) :
    sep S q cs i j≤p' i+p' j := by
  rw [ParityInsert.transpose] at nz
  rw [ParityTight.sep_symm,AddCommMonoid.add_comm]
  exact z.transpose.normal nz

#print axioms normal
#print axioms reversed
end Input
end PortChart.Exit.Border
