import ParitySolver

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
# Completeness of the inverse witnesses for a given terminal table
An injective square map admits a left inverse. A valid terminal Cert can
therefore always be encoded as finite data that pass the verifier. This is
a relative completeness result. Existence of a terminal state is separate.
-/
namespace ParityWitness
open Lean.Grind ParityRank ParityConverse ParityCheck ParityBud ParityBridge
open ParityLayout ParityTerminal ParitySolver ParityFast ParityPenalty
variable {V F P J : Type} [Field F] [DecidableEq V]

theorem inverse (A : V → V → F) (rs xs : List V)
    (hr : rs.Nodup) (hx : xs.Nodup) (eq : rs.length = xs.length) (ker : Free A rs xs) :
    ∃ L : V → V → F, ∀ x ∈ xs, ∀ y ∈ xs, left A L rs x y = if x=y then 1 else 0 := by
  let rhs (j i : V) : F := if i=j then 1 else 0
  have sol := fun j => free_solve A rs xs hx eq ker (rhs j)
  let L := fun x j => Classical.choose (sol j) x
  have hl : ∀ i ∈ rs, ∀ j ∈ rs, left L A xs i j = if i=j then 1 else 0 := by
    intro i hi j _
    exact Classical.choose_spec (sol j) i hi
  refine ⟨L,?_⟩
  intro x hx' y hy
  let c := fun z => left A L rs z y
  let d := fun z => if z = y then (1:F) else 0
  have h0 : ∀ i ∈ rs, dot A xs (fun z => 1*c z - 1*d z) i = 0 := by
    intro i hi
    have hc : dot A xs c i = A i y := by
      change mv A xs (mv L rs (fun j => A j y)) i = A i y
      rw [←compose L A]
      have he : mv (left L A xs) rs (fun j => A j y) i =
          lin rs (fun j => (if i=j then (1:F) else 0) * A j y) := by
        apply congr_lin
        intro j hj
        rw [hl i hi j hj]
      rw [he,pick rs (fun j => A j y) i hi hr]
    rw [dot_sub,hc]
    have hd : dot A xs d i = A i y := dot_pivot A xs hx y hy i
    rw [hd]
    grind
  have := ker _ h0 x hx'
  change c x = d x
  grind

variable [IntModule P] [LE P] [DecidableLE P] [DecidableEq P] [DecidableEq F] [DecidableEq J]
variable {A : V → V → F} {rs : List V} {G B : Pairs V} {w : V × V → P}

def pack (z : Cert A rs G w B J) (L H : V → V → F) : Data V V F P J :=
  ⟨z.N,z.cs,z.t,z.M,z.K,L,H,z.a,z.q,z.s⟩

theorem pack_valid (z : Cert A rs G w B J) (L H : V → V → F)
    (hl : ∀ x ∈ ends B, ∀ y ∈ ends B, left A L rs x y = if x=y then 1 else 0)
    (hh : ∀ x ∈ dc (z.cs.map z.t), ∀ y ∈ dc (z.cs.map z.t),
      left z.M H (dr (z.cs.map z.t)) x y = if x=y then 1 else 0) :
    accept A rs G w B (pack z L H) = true := by
  let X := ends B
  let Y := ends z.N
  let D := dr (z.cs.map z.t)
  let E := dc (z.cs.map z.t)
  let M := restrict z.M (X++D) (Y++E)
  have nd : (D++E).Nodup :=
    (split_dummy _).nodup_iff.mpr (List.nodup_append.mp z.distinct).2.1
  obtain ⟨_,he,_⟩ := List.nodup_append.mp nd
  have same : ∀ x ∈ X++D, ∀ y ∈ Y++E, M x y = z.M x y :=
    fun _ hx _ hy => if_pos (And.intro hx hy)
  have mult : ∀ x ∈ X++D, ∀ b : V → F, mv M E b x = mv z.M E b x := by
    intro x hx b
    apply congr_lin
    intro y hy
    rw [same x hx y (List.mem_append.mpr (.inr hy))]
  unfold M at same mult
  simp only [X,Y,D,E] at same mult
  unfold accept
  dsimp only [pack]
  apply _root_.decide_eq_true
  refine ⟨z.part,z.distinct,z.feasible.1,z.feasible.2.1,he,hl,?_,?_,?_,z.hn,z.realCut,
    z.dummyCut,z.nonneg,z.df1in,z.df1out,?_,z.df3⟩
  · intro x hx y hy
    rw [←hh x hx y hy]
    apply congr_lin
    intro i hi
    dsimp only
    rw [same i (List.mem_append.mpr (.inr hi)) y (List.mem_append.mpr (.inr hy))]
  · intro x hx y hy
    have xx : x ∈ X++D := List.mem_append.mpr (.inr hx)
    rw [mult x xx, same x xx y (List.mem_append.mpr (.inl hy))]
    exact z.repr.solve x hx y hy
  · intro i hi y hy
    rw [←z.repr.real i hi y hy]
    apply congr_lin
    intro x hx
    have xx : x ∈ X++D := List.mem_append.mpr (.inl hx)
    dsimp only [sch]
    rw [same x xx y (List.mem_append.mpr (.inl hy)),mult x xx]
  · intro x hx y hy
    rw [same x hx y hy]
    exact z.df2 x y

theorem encode (z : Cert A rs G w B J) (hr : rs.Nodup) :
    ∃ L H, accept A rs G w B (pack z L H) = true := by
  let X := ends B
  let D := dr (z.cs.map z.t)
  let E := dc (z.cs.map z.t)
  have nd : (D++E).Nodup :=
    (split_dummy _).nodup_iff.mpr (List.nodup_append.mp z.distinct).2.1
  obtain ⟨hd,he,_⟩ := List.nodup_append.mp nd
  obtain ⟨L,hl⟩ := inverse A rs X hr z.feasible.2.1 z.feasible.1.symm z.feasible.2.2
  obtain ⟨H,hh⟩ := inverse z.M D E hd he (by simp [D,E,dr,dc]) z.repr.pivot
  exact ⟨L,H,pack_valid z L H hl hh⟩

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
theorem accepts_padded (G U : Pairs V) (H : P) (hd : ∀ e ∈ G, e ∉ U)
    (big : radius G w + radius G w < H)
    (z : Cert A rs (G++U) (extend U w H) B J) (hr : rs.Nodup)
    (order : List V) (ord : order.Perm (ends B ++ dr (z.cs.map z.t))) :
    ∃ L D, validate A rs G w (.padded U H B (pack z L D) order) =
      some (decode G U w H B) ∧ ParityEnumerate.Correct A rs G w (decode G U w H B) := by
  obtain ⟨L,D,h⟩ := encode z hr
  have hn : ¬ H ≤ radius G w + radius G w := by grind
  have fast := (fast_iff A rs (G++U) _ B (pack z L D) order).mpr ⟨ord,h⟩
  refine ⟨L,D,?_,one_call A rs G U B w H hd big _ h⟩
  rw [validate,if_pos ⟨hd,hn,fast⟩]

#print axioms inverse
#print axioms pack_valid
#print axioms encode
#print axioms accepts_padded
end ParityWitness
