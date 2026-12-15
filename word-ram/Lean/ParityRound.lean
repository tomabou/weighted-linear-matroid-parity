import ParityAugPrice
import ParityBRDeepest

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
From two PD branches to the next represented basis and the dual
inequalities, with no matching, copy values or inverse as input.
This is a conditional local step. In particular the plan and forest
must describe the same input to this step.
-/
namespace ParityRound
open Lean.Grind ParityBR ParityBridge ParityBud ParityPeelPass ParityPeelMixed
  ParityInstall ParityAugment ParityNonzero ParityFixDual ParityInsertAug ParityRank
  ParityAugPrice ParitySelect

variable {V K F P R : Type} [Field F] [DecidableEq V] [IntModule P] [LE P] [LT P]
  [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {B N B' N' H D E U W L Z : List V} {M K₀ : V → V → F}
  {A : R → V → F} {rs : List R} {xs ys : List (Gate V)}
  {G : Graph V} {sup : V → V → Prop}
  (d : ParityTight.Dual G sup K P)
  (z : Plan d M B N B' N' H D E U W L Z xs ys)
  (old : Basis A rs B) (rep : Represents A rs B N (D++U) (E++W) M K₀)

def Output (d : ParityTight.Dual G sup K P) (A : R → V → F) (rs : List R)
    (M : V → V → F) (B N B' N' D E U W L Z : List V) (xs ys : List (Gate V)) : Prop :=
  let T := ys.map Gate.row
  let J := ys.map Gate.col
  let Q := sep d.S d.q d.cs
  Basis A rs B' ∧
  ∃ m, Match G (fun i => i ∈ (L++U)++(Z++W)) m ∧ Only M (L++U) (Z++W) m ∧
    let a := tags (L++U) m ys
    let C := build a m M ys
    Schedule (L++U) (Z++W) m a ys ∧ Free C ((L++U)++J) ((Z++W)++T) ∧
    ∃ G₁ h, Updated d B N D E U W xs ys a m h ∧
      (∀ S, Product ((B++(D++U))++J) ((B'++(D++T))++W) S C G₁) ∧
      (∃ K₁, Represents A rs B' N' (D++T) (E++J) G₁ K₁) ∧
      (∀ S I, T.Perm (I++S) → Free G₁ S (S.map a.row)) ∧
      let u := ParityPivotDual.col ((B++(D++U))++J) h
      let post := current B' N' D E T J G₁
      let out := run post (program xs ys)
      Feas post Q u ∧ legal post (program xs ys) ∧ Feas out Q u ∧
      (∀ p ∈ xs++ys, Full out p) ∧
      ∃ K₂, Represents A rs B' N' (D++T) (E++J) out K₂

include z old rep
theorem augment (uniquePath : Unique G (fun i => i ∈ (L++U)++(Z++W))) :
    Output d A rs M B N B' N' D E U W L Z xs ys := by
  obtain ⟨m,mat,oo,sch,full,basis,G₁,prod,chart,subs,ok,done,last⟩ :=
    ParitySelect.unique z.labels z.data z.orient z.fresh z.rows z.cols old rep d z.exactSupport uniquePath
  obtain ⟨h,up,now,fin⟩ := ParityAugPrice.after d z mat oo sch full (prod _) ok
  exact ⟨basis,m,mat,oo,sch,full,G₁,h,up,prod,chart,subs,now,ok,fin,done,last⟩

theorem route {f : ParityPD.Frame V} (r : ParityAugment.Route G f (L++U) (Z++W)) :
    Output d A rs M B N B' N' D E U W L Z xs ys :=
  augment d z old rep (path r (basic z.labels))

open ParityBRPath ParityBRRoute ParityBRSweep
variable {I Q T : Type} [DecidableEq I] {g : ParityGuard.Frame V I Q} {f : ParityPD.Frame V}
    {world J₁ J₂ L₁ L₂ : List V} {u v x y : V} {time : Nat} {left right : V → Prop}

theorem forest (F₀ : ParityForest.Forest g T) (scene : Scene G f)
    (dict : Dictionary G f world)
    (a : ParityBRSecond.Route f G world left (prior_to f time) J₁ v L₁ x)
    (b : ParityBRSecond.Route f G world right (prior_to f time) J₂ u L₂ y)
    (oJ : f.output J₁) (eJ : J₁.getLast? = some v)
    (oK : f.output J₂) (eK : J₂.getLast? = some u)
    (inc : (J₁++L₁)++(J₂++L₂) ⊆ world)
    (layout : ((J₁++L₁)++(J₂++L₂)).Perm ((L++U)++(Z++W)))
    (separate : ∀ i ∈ J₁++L₁, ∀ j ∈ J₂++L₂, f.label i → f.label j → g.block i ≠ g.block j)
    (edge : Bridge F₀ G f (J₁++L₁) (J₂++L₂) x y) :
    Output d A rs M B N B' N' D E U W L Z xs ys := by
  have nd := layout.nodup_iff.mpr (basic z.labels)
  have eq : (fun i => i ∈ (L++U)++(Z++W)) = (fun i => i ∈ (J₁++L₁)++(J₂++L₂)) :=
    funext (fun _ => propext layout.mem_iff.symm)
  apply augment d z old rep
  rw [eq]
  exact ParityBRDeepest.ap3 F₀ scene dict a b oJ eJ oK eK inc nd separate edge

#print axioms augment
#print axioms route
#print axioms forest
end ParityRound
