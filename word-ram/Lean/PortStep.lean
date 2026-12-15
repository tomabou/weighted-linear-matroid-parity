import PaidPorts
import EdgeStep

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Rebuild both tip routes and the cut localization certificate after
the dial fires. A paid cut at the former zero-price normal line is allowed. -/
namespace PortStep
open Lean.Grind ParityCode ParityPrice ParityGrowthSolve ParityBud
  ParityCollision ImmReady ImmBuild ParityGuard ImmPanel ParityDial ParityPriceMotion
variable {F P : Type} (u : Input F P) [Field F] [IntModule P] [LE P] [DecidableEq F]
  [DecidableLE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  [DecidableEq P] (sc : Scalars P)
  {t : ParityInit.Table Nat F} {z : Result P} {r g a : Nat} (b : Ready u t z r g a)
  (v : ParityPriceEvent.Valid u sc t) (w : Certificate u sc t z)
  (out : ParityGrowthSolve.run u sc t = some z)
  {x : Lex P} (f : Fired (ParityClipRay.setup (ImmPanel.valid u sc b v w out)
    (ImmDial.signs u sc b v w out)) x)

include f

theorem cut (c : Nat → Prop) (hc : (EdgeStep.graph f).pos c) :
    ∃ k ∈ g/2 :: cuts u t, c = fun i => ImmDual.sets S (T u) g a k i = true := by
  obtain ⟨k,hk,_,e⟩ := hc
  exact ⟨k,hk,e⟩

theorem cover (c : Nat → Prop) (hc : (EdgeStep.graph f).pos c) :
    ∃ k, (ParityGrowth.source t.B k = true ∨ k = g/2) ∧
    ∀ i, c i → (front u t z r g a).block i = k := by
  obtain ⟨k,hk,rfl⟩ := cut u sc b v w out f c hc
  refine ⟨k,?_,?_⟩
  · exact (List.mem_cons.mp hk).elim Or.inr (fun h => .inl (enabled u t k h).2)
  intro i hi
  rcases List.mem_cons.mp hk with eq|m
  · subst k
    simp only [ImmDual.sets,↓reduceIte,ImmDual.inside,decide_eq_true_eq] at hi
    rcases hi with rfl|rfl|rfl
    · exact ImmFrame.tip _ _ _ _ _ _
    · exact ImmFrame.names u _ _ _ _ _ _ b.data.memG
    · exact (ImmFrame.names u _ _ _ _ _ _ b.data.memA).trans b.data.together.symm
  · rw [ImmDual.sets,if_neg (fun e : k = g/2 => (info u b sc v).fresh (e ▸ m))] at hi
    exact ImmFrame.confined u b _ k m i hi

theorem paths : ImmPath.Paths (EdgeStep.graph f) (T u) (D u) g a := by
  have old := ImmApply.edits u sc b v w out
  have found := EdgeStep.inner (ImmPanel.valid u sc b v w out) f
  have tg : (front u t z r g a).block (T u) = (front u t z r g a).block g :=
    (ImmFrame.tip _ _ _ _ _ _).trans (ImmFrame.names u _ _ _ _ _ g b.data.memG).symm
  have ta : (front u t z r g a).block (T u) = (front u t z r g a).block a :=
    (ImmFrame.tip _ _ _ _ _ _).trans
      (b.data.together.trans (ImmFrame.names u _ _ _ _ _ a b.data.memA).symm)
  have gt := (old.gate (T u)).mpr rfl
  have atip := (old.mate (T u)).mpr rfl
  refine PaidPorts.certify b.nd ((found _ _ tg).mpr (old.rev _ _ gt)) ((found _ _ tg.symm).mpr gt)
    ((found _ _ ta).mpr (old.rev _ _ atip)) ((found _ _ ta.symm).mpr atip) ?_
  intro c hc
  obtain ⟨k,hk,rfl⟩ := cut u sc b v w out f c hc
  rcases List.mem_cons.mp hk with eq|m
  · right
    refine ⟨?_,fun h => Bool.false_ne_true ((ImmStatic.bare u b _ List.mem_cons_self k hk).symm.trans h)⟩
    intro i hi
    simpa only [ImmDual.sets,eq,↓reduceIte,ImmDual.inside,decide_eq_true_eq,
      List.mem_cons,List.not_mem_nil,or_false] using hi
  · left
    intro i hi
    change ImmDual.sets S (T u) g a k i ≠ true
    rw [ImmDual.sets,if_neg (fun e : k = g/2 => (info u b sc v).fresh (e ▸ m)),
      b.off k m i (by simp at hi ⊢; grind)]
    decide

#print axioms cut
#print axioms cover
#print axioms paths
end PortStep
