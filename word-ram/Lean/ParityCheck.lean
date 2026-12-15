import ParityTerminal

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
# A finite, executable terminal verifier
The inverse witnesses for A_B and M_DE can be obtained by elimination.
No minimization or quantification over alternative bases occurs in 'accept'.
The pair-weight sum is evaluated in an ordered additive group.
-/
namespace ParityCheck
open Lean.Grind ParityLayout ParityRank ParityBridge ParityBud ParityTerminal
variable {V R F P J : Type} [Field F]

def left (A : R → V → F) (L : V → R → F) (rs : List R) (x y : V) :=
  mv L rs (fun i => A i y) x

theorem compose (A : R → V → F) (L : V → R → F) (rs : List R)
    (X : List V) (b : V → F) (x : V) :
    mv (left A L rs) X b x = mv L rs (mv A X b) x := by
  simp only [left, mv, ←lin_left, ←lin_right]
  rw [swap_lin]
  apply congr_lin
  intro i _
  apply congr_lin
  intro y _
  grind

variable [DecidableEq V]

theorem pick (X : List V) (b : V → F) (x : V) (hx : x ∈ X) (hd : X.Nodup) :
    lin X (fun y => (if x=y then (1:F) else 0)* b y) = b x := by
  induction X with
  | nil => simp at hx
  | cons z zs ih =>
    rw [cons_lin]
    obtain ⟨hn,hr⟩ := List.nodup_cons.mp hd
    rcases List.mem_cons.mp hx with h|h
    · subst z
      have hz : lin zs (fun y => (if x=y then (1:F) else 0)* b y) = 0 := by
        apply zero_lin
        intro y hy
        have neq : x ≠ y := fun he => hn (he.symm ▸ hy)
        rw [if_neg neq]
        grind
      rw [hz,if_pos rfl]
      grind
    · have neq : x ≠ z := fun he => hn (he ▸ h)
      rw [ih h hr,if_neg neq]
      grind

theorem inverse_independent (A : R → V → F) (L : V → R → F)
    (rs : List R) (X : List V) (hd : X.Nodup)
    (hl : ∀ x ∈ X, ∀ y ∈ X, left A L rs x y = if x=y then (1:F) else 0) :
    independent A rs X := by
  intro b hz x hx
  have ht : mv L rs (mv A X b) x = 0 := by
    apply zero_lin
    intro i hi
    rw [hz _ hi]
    grind
  rw [←compose] at ht
  have h : mv (left A L rs) X b x =
      lin X (fun y => (if x=y then (1:F) else 0)* b y) := by
    apply congr_lin
    intro y hy
    rw [hl x hx y hy]
  rwa [h,pick X b x hx hd] at ht

/-- Finite data, with functions accessed only at listed indices. -/
structure Data (R V F P J : Type) where
  N : Pairs V
  cs : List J
  t : J → V × V
  M : V → V → F
  K : V → V → F
  origInv : V → R → F
  dummyInv : V → V → F
  a : V → P
  q : J → P
  s : J → V → Bool

def restrict (M : V → V → F) (U W : List V) (x y : V) :=
  if x ∈ U ∧ y ∈ W then M x y else 0

variable [IntModule P] [LE P] [DecidableLE P] [DecidableEq P] [DecidableEq F] [DecidableEq J]

def accept (A : R → V → F) (rs : List R) (G : Pairs V) (w : V × V → P)
    (B : Pairs V) (z : Data R V F P J) : Bool :=
  let X := ends B
  let Y := ends z.N
  let D := dr (z.cs.map z.t)
  let E := dc (z.cs.map z.t)
  let M := restrict z.M (X++D) (Y++E)
  decide (G.Perm (B++z.N) ∧ (X++Y++ends (z.cs.map z.t)).Nodup ∧
    X.length = rs.length ∧ X.Nodup ∧ E.Nodup ∧
    (∀ x ∈ X, ∀ y ∈ X, left A z.origInv rs x y = if x=y then (1:F) else 0) ∧
    (∀ x ∈ E, ∀ y ∈ E, left M z.dummyInv D x y = if x=y then (1:F) else 0) ∧
    (∀ x ∈ D, ∀ y ∈ Y, mv M E (fun d => z.K d y) x = M x y) ∧
    (∀ i ∈ rs, ∀ y ∈ Y, mv A X (fun x => sch M z.K E x y) i = A i y) ∧
    z.cs.Nodup ∧
    (∀ j ∈ z.cs, ∀ e ∈ B++z.N, z.s j e.1 = z.s j e.2) ∧
    (∀ j ∈ z.cs, ∀ k ∈ z.cs, (z.s j (z.t k).1 ≠ z.s j (z.t k).2 ↔ j = k)) ∧
    (∀ j ∈ z.cs, 0 ≤ z.q j) ∧
    (∀ e ∈ B, z.a e.1 + z.a e.2 = -(w e)) ∧
    (∀ e ∈ z.N, z.a e.1 + z.a e.2 = w e) ∧
    (∀ x ∈ X++D, ∀ y ∈ Y++E, M x y ≠ 0 →
        sep z.s z.q z.cs x y ≤ z.a x + z.a y) ∧
    (∀ j ∈ z.cs, z.a (z.t j).1 + z.a (z.t j).2 = z.q j))

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem sound (A : R → V → F) (rs : List R) (G : Pairs V) (w : V × V → P)
    (B : Pairs V) (z : Data R V F P J) (ha : accept A rs G w B z = true) :
    Minimum A rs G w B := by
  let X := ends B
  let Y := ends z.N
  let D := dr (z.cs.map z.t)
  let E := dc (z.cs.map z.t)
  let M := restrict z.M (X++D) (Y++E)
  unfold accept at ha
  dsimp only at ha
  obtain ⟨part,nd,sz,xd,ed,invA,invD,solve,real,hn,rc,dc',nn,df1b,df1n,df2,df3⟩ :=
    _root_.of_decide_eq_true ha
  have ba : Basis A rs X := ⟨sz,xd,inverse_independent _ _ _ _ xd invA⟩
  have bd : Free M D E := inverse_independent _ _ _ _ ed invD
  have rep : Represents A rs X Y D E M z.K := ⟨bd,solve,real⟩
  have full : ∀ x y, M x y ≠ 0 → sep z.s z.q z.cs x y ≤ z.a x + z.a y := by
    intro x y h
    by_cases hxy : x ∈ X++D ∧ y ∈ Y++E
    · exact df2 x hxy.1 y hxy.2 h
    · exact False.elim (h (if_neg hxy))
  exact minimum_of_certificate (J:=J) ⟨z.N,z.cs,z.t,M,z.K,part,nd,ba,rep,
    z.a,z.q,z.s,hn,rc,dc',nn,df1b,df1n,full,df3⟩

#print axioms compose
#print axioms pick
#print axioms inverse_independent
#print axioms sound
end ParityCheck
