import ParityPad

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-!
Project only the terminal certificate. In general the edge predicate
cannot be projected since new ties can appear. In particular neither
the ranks nor the old positive cuts have to survive as positive cuts.
-/
namespace ParityUnperturb
open Lean.Grind ParityCode ParityPad ParityBud ParityLayout ParityTerminal ParityBridge
  ParityPenalty ParityWitness ParitySolver ParityFast
variable {P Q F V J : Type} [IntModule P] [IntModule Q] [LE P] [LE Q]
structure Forget (Q P : Type) [IntModule Q] [IntModule P] [LE Q] [LE P] where
  map : Q → P
  zero : map 0 = 0
  add : ∀ x y, map (x+y) = map x + map y
  mono : ∀ x y, x ≤ y → map x ≤ map y

variable (π : Forget Q P)

theorem negative (x : Q) : π.map (-x) = -π.map x := by
  have h := π.add (-x) x
  rw [show -x+x=0 by grind,π.zero] at h
  grind

theorem separate (s : J → V → Bool) (q : J → Q) (cs : List J) (i j : V) :
    π.map (sep s q cs i j) = sep s (π.map ∘ q) cs i j := by
  induction cs with
  | nil => exact π.zero
  | cons a as ih =>
    rw [sep,sep,π.add,ih]
    split <;> simp only [π.zero,Function.comp_apply]

variable [Field F] {A : V → V → F} {rs : List V} {G sol : Pairs V}
    {v : V × V → Q} {w : V × V → P}

def project (z : Cert A rs G v sol J) (weights : ∀ e ∈ G, π.map (v e) = w e) :
    Cert A rs G w sol J where
  N := z.N
  cs := z.cs
  t := z.t
  M := z.M
  K := z.K
  part := z.part
  distinct := z.distinct
  feasible := z.feasible
  repr := z.repr
  a := π.map ∘ z.a
  q := π.map ∘ z.q
  s := z.s
  hn := z.hn
  realCut := z.realCut
  dummyCut := z.dummyCut
  nonneg j hj := π.zero ▸ π.mono _ _ (z.nonneg j hj)
  df1in e he := by
    simp only [Function.comp_apply,←π.add,z.df1in _ he,negative,
      weights e (z.part.mem_iff.mpr (List.mem_append_left _ he))]
  df1out e he := by
    simp only [Function.comp_apply,←π.add,z.df1out _ he,
      weights e (z.part.mem_iff.mpr (List.mem_append_right _ he))]
  df2 i j nz := by
    rw [←separate,Function.comp_apply,Function.comp_apply,←π.add]
    exact π.mono _ _ (z.df2 _ _ nz)
  df3 j hj := by simp only [Function.comp_apply,←π.add,z.df3 _ hj]

variable [DecidableEq F] [DecidableEq P] [DecidableLE P]
  [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  (u : Input F P) (sc : Scalars P)

def answer (sol : Pairs Nat) :=
  ParityPenalty.decode u.G (extra u) u.w (penalty u sc) sol

theorem certified {sol : Pairs Nat}
    (z : Cert (matrix u) u.rows (u.G ++ extra u)
      (extend (extra u) u.w (penalty u sc)) sol Nat) :
    Approved u (answer u sc sol) := by
  have nd := (split_dummy (z.cs.map z.t)).nodup_iff.mpr (List.nodup_append.mp z.distinct).2.1
  obtain ⟨h₁,h₂,_⟩ := List.nodup_append.mp nd
  obtain ⟨L,hl⟩ := inverse (matrix u) u.rows (ends sol) List.nodup_range z.feasible.2.1
    z.feasible.1.symm z.feasible.2.2
  obtain ⟨R,hr⟩ := inverse z.M _ _ h₁ h₂ (by simp [dr,dc]) z.repr.pivot
  let data := pack z L R
  let rows := ends sol ++ dr (data.cs.map data.t)
  have hv : fastAccept (matrix u) u.rows (u.G ++ extra u)
      (extend (extra u) u.w (penalty u sc)) sol data rows = true :=
    (fast_iff _ _ _ _ _ _ _).mpr ⟨List.Perm.refl _,pack_valid _ _ _ hl hr⟩
  have hi := high u sc
  refine ⟨.padded (extra u) (penalty u sc) sol data rows,?_⟩
  rw [validate,if_pos ⟨disjoint u,by grind,hv⟩]
  rfl

theorem terminal {sol : Pairs Nat} {v : Nat × Nat → Q}
    (z : Cert (matrix u) u.rows (u.G ++ extra u) v sol Nat)
    (weights : ∀ e ∈ u.G ++ extra u, π.map (v e) = extend (extra u) u.w (penalty u sc) e) :
    Approved u (answer u sc sol) ∧ u.right (answer u sc sol) :=
  let h := certified u sc (project π z weights)
  ⟨h,ParityPad.sound u h⟩

#print axioms negative
#print axioms separate
#print axioms certified
#print axioms terminal
end ParityUnperturb
