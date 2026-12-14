import ParityAdvance
import ParityWitness

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-! Construction and soundness of a terminal certificate. -/
namespace ParityFinish
open Lean.Grind ParityLayout ParityBridge ParityBud ParityPenalty ParitySolver
  ParityWitness ParityTerminal ParityDefect ParityCheck
  ParityEnumerate

variable {V F P J : Type} [Field F] [DecidableEq V]
  [IntModule P] [LE P] [DecidableLE P]
  {A : V → V → F} {rs : List V} {G U sol rem : Pairs V} {w : V × V → P}
  {b₀ B : List V} {k : Nat} {pen : P}

/-- A concrete candidate assembled from the terminal array and two inverses.
    There are no requirements on results of a Boolean verifier here. -/
inductive Ready (A : V → V → F) (rs : List V) (G U : Pairs V)
    (w : V × V → P) (pen : P) (b₀ : List V) (k : Nat) :
    Candidate V F P J → Prop where
  | mk {sol : Pairs V} (hist : Steps (G++U) b₀ (ends sol) k)
       (z : Cert A rs (G++U) (extend U w pen) sol J)
       (L D : V → V → F) (order : List V)
       (ord : order.Perm (ends sol ++ dr (z.cs.map z.t)))
       (hl : ∀ x ∈ ends sol, ∀ y ∈ ends sol, left A L rs x y = if x=y then 1 else 0)
       (hd : ∀ x ∈ dc (z.cs.map z.t), ∀ y ∈ dc (z.cs.map z.t),
          left z.M D (dr (z.cs.map z.t)) x y = if x=y then 1 else 0) :
       Ready A rs G U w pen b₀ k (.padded U pen sol (pack z L D) order)

omit [DecidableLE P] in
theorem assemble (hr : rs.Nodup) (hist : Steps (G++U) b₀ (ends sol) k)
    (z : Cert A rs (G++U) (extend U w pen) sol J) :
    ∀ order, order.Perm (ends sol ++ dr (z.cs.map z.t)) →
      ∃ L D, Ready A rs G U w pen b₀ k (.padded U pen sol (pack z L D) order) := by
  intro order ho
  have nd : (dr (z.cs.map z.t) ++ dc (z.cs.map z.t)).Nodup :=
    (split_dummy _).nodup_iff.mpr (List.nodup_append.mp z.distinct).2.1
  obtain ⟨hd,he,_⟩ := List.nodup_append.mp nd
  obtain ⟨L,hl⟩ := inverse A rs (ends sol) hr z.feasible.2.1 z.feasible.1.symm z.feasible.2.2
  obtain ⟨D,hh⟩ := inverse z.M _ _ hd he (by simp [dr,dc]) z.repr.pivot
  exact ⟨L,D,.mk hist z L D order ho hl hh⟩

omit [DecidableLE P] in
theorem initial (hr : rs.Nodup) (part : (G++U).Perm (sol++rem))
    (dist : (ends sol ++ ends rem).Nodup) (basis : Basis A rs (ends sol))
    (M K : V → V → F) (rep : Represents A rs (ends sol) (ends rem) [] [] M K)
    (a : V → P) (eqi : ∀ e ∈ sol, a e.1 + a e.2 = -(extend U w pen e))
    (eqo : ∀ e ∈ rem, a e.1 + a e.2 = extend U w pen e)
    (feas : ∀ i j, M i j ≠ 0 → 0 ≤ a i + a j)
    (t : J → V × V) :
    ∃ c : Candidate V F P J, Ready A rs G U w pen (ends sol) 0 c := by
  let z : Cert A rs (G++U) (extend U w pen) sol J :=
    ⟨rem,[],t,M,K,part,by simpa [ends] using dist,basis,rep,a,fun _ => 0,fun _ _ => false,
     by simp,by simp,by simp,by simp,eqi,eqo,feas,by simp⟩
  obtain ⟨L,D,h⟩ := assemble hr (Steps.stop _) z _ (List.Perm.refl _)
  exact ⟨_,h⟩

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
open ParityBR ParityPeelPass ParityPeelMixed ParityRound
omit [DecidableLE P] in
theorem last {N D E H L Z R W : List V} {M K₀ : V → V → F}
    {xs ys : List (Gate V)} {g : Graph V} {sup : V → V → Prop}
    {t : J → V × V} {f : ParityPD.Frame V}
    (d : ParityTight.Dual g sup J P)
    (z : ParityAugPrice.Plan d M B N (ends sol) (ends rem) H D E R W L Z xs ys)
    (final : ParityClose.Final d B D E R xs ys (G++U) sol rem (extend U w pen) t)
    (old : Basis A rs B) (rep : Represents A rs B N (D++R) (E++W) M K₀)
    (r : ParityAugment.Route g f (L++R) (Z++W))
    (hr : rs.Nodup) (hist : Steps (G++U) b₀ B k) (ap : AP1 B (L++Z) (G++U)) :
    ∃ c : Candidate V F P J, Ready A rs G U w pen b₀ (k+1) c := by
  obtain ⟨cert⟩ := ParityClose.certificate d z final (ParityRound.route d z old rep r)
  have chain : Steps (G++U) b₀ (ends sol) (k+1) := by
    induction hist with
    | stop => exact .next z.labels ap (.stop _)
    | next s p _ ih => exact .next s p (ih z final old rep ap)
  obtain ⟨L₀,D₀,h⟩ := assemble hr chain cert _ (List.Perm.refl _)
  exact ⟨_,h⟩

variable [DecidableEq F] [DecidableEq J] [DecidableEq P]

omit [OrderedAdd P] in
theorem facts (hd : ∀ e ∈ G, e ∉ U) (big : radius G w + radius G w < pen)
    (nd : (ends (G++U)).Nodup) (start : Basis A rs b₀)
    {c : Candidate V F P J} (z : Ready A rs G U w pen b₀ k c) :
    (validate A rs G w c).isSome = true ∧ 2*k ≤ rs.length := by
  cases z with
  | @mk sol hist cert L D order ord hl hh =>
    have ok := pack_valid cert L D hl hh
    have fast := (ParityFast.fast_iff _ _ _ _ _ _ _).mpr ⟨ord,ok⟩
    have hn : ¬ pen ≤ radius G w + radius G w := by grind
    rw [validate,if_pos ⟨hd,hn,fast⟩]
    have count := rounds_le nd hist
    rw [start.1] at count
    exact ⟨rfl,by omega⟩

#print axioms assemble
#print axioms initial
#print axioms last
#print axioms facts
end ParityFinish
