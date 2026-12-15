import ParityConnectWitness

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-! A single outcome simultaneously preserves all unvisited interiors
under the old guard and all requested waiting witnesses. -/
namespace ParityConnectJoint
open Lean.Grind ParityBud ParityRank ParityBridge ParityOptimal ParityConverse
  ParityShieldTerm ParityConnectBlock ParityConnectJoin ParityConnectPivot
  ParityInsertAug ParityPeelPass ParityFixDual ParityAugPrice ParityAugment
  ParityPeelMixed ParityInstall ParityNonzero ParityBR ParitySelect ParityRound
  ParityConnectWitness ParityShieldRound
variable {V K F P R : Type} [Field F] [DecidableEq V] [IntModule P] [LE P] [LT P]
    [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {B N B' N' D E U W H L Z : List V} {xs ys : List (Gate V)}
    {M G₁ : V → V → F} {G : Graph V} {A : R → V → F} {rs : List R}
    {d : ParityTight.Dual G (edge M (B++(D++U)) (N++(E++W))) K P}

def jointResult (d : ParityTight.Dual G (edge M (B++(D++U)) (N++(E++W))) K P)
    (A : R → V → F) (rs : List R) (B' N' H L Z : List V) (xs ys : List (Gate V)) :=
    Basis A rs B' ∧ ∃ m G₂ h out,
      let a := tags (L++U) m ys
      let T := ys.map Gate.row
      let C := ys.map Gate.col
      let u := ParityPivotDual.col ((B++(D++U))++C) h
      Match G (fun i => i ∈ (L++U)++(Z++W)) m ∧
      Updated d B N D E U W xs ys a m h ∧
      (∀ S, Product ((B++(D++U))++C) ((B'++(D++T))++W) S (build a m M ys) G₂) ∧
      out = run (current B' N' D E T C G₂) (program xs ys) ∧
      Feas out (sep d.S d.q d.cs) u ∧ (∀ p ∈ xs++ys, Full out p) ∧
      (∃ K₂, Represents A rs B' N' (D++T) (E++C) out K₂) ∧
      Protected d M out N N' D E W H Z ys ∧
      ∀ J I F₀ R₀ C₀ V₀ V₁ Alt X Y,
        Request d B' N' L Z xs ys J I F₀ R₀ C₀ V₀ V₁ Alt X Y →
        GoodWitness out d.S d.q d.cs u X Y

theorem joint (z : Plan d M B N B' N' H D E U W L Z xs ys)
    (guard : ∀ p ∈ xs, ParityShieldCarry.Guard M (B++(D++U)) (N++(E++W)) (sep d.S d.q d.cs) d.h p)
    (outcome : Output d A rs M B N B' N' D E U W L Z xs ys) :
    jointResult d A rs B' N' H L Z xs ys := by
  obtain ⟨basis,n,mm,oo,sc,ff,F₂,g,up,pd,_,_,ok,legal,fin,done,repr⟩ := outcome
  refine ⟨basis,n,F₂,g,_,mm,up,pd,rfl,fin,done,repr,?_,?_⟩
  · intro k i j ih jn jn' cut tight
    exact restored d z oo sc ff (pd _) up guard mm ih jn jn' cut ok legal tight
  · intro J I F₀ R₀ C₀ V₀ V₁ Alt X Y req
    exact moved z mm oo sc up req ff (pd _) ok legal

theorem route {f : ParityPD.Frame V} {old new : List K} {g : K → Gate V} {K₀ : V → V → F}
    (z : ParityConnect.Board d B' N' H L Z g old new)
    (guard : ∀ p ∈ old.map g, ParityShieldCarry.Guard M (B++(D++U)) (N++(E++W))
      (sep d.S d.q d.cs) d.h p)
    (base : Basis A rs B) (rep : Represents A rs B N (D++U) (E++W) M K₀)
    (r : Route G f (L++U) (Z++W)) :
    jointResult d A rs B' N' H L Z (old.map g) (ParityConnect.reserved d.S g (L++U) (Z++W) new) :=
  joint (ParityConnect.plan z r) guard (ParityConnect.round z base rep r)

#print axioms joint
#print axioms route
end ParityConnectJoint
