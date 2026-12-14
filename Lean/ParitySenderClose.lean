import ParitySenderCuts

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
A common input to path generation, recognition, pivoting and final
validation. All data refer to the same tight graph. The original and
replacement dummy pairs are distinguished by the Slots layout.
-/
namespace ParitySenderClose
open Lean.Grind ParitySenderTrack ParitySenderPair ParityUnits ParityGuard ParityBR
  ParitySenderCuts ParitySenderReal ParityBud ParityOptimal ParityBridge ParityDefect
  ParityConnect ParityPeelPass ParityLayout ParitySolver ParityPenalty
variable {V K L P : Type} {g : Frame V K P} {u : Units g L} {G : Graph V}
  {x y : V} {A : Atlas u G} {input : Pairs V}
  {F Q C : Type} [Field F] [DecidableEq V] [IntModule Q] [LE Q] [LT Q]
  {B N B' N' D E U W H R Z b₀ rs : List V} {M K₀ B₀ : V → V → F} {p : C → Gate V}
  {d : ParityTight.Dual G (ParityNonzero.edge M (B++(D++U)) (N++(E++W))) C Q}
  {old new : List C}

structure Hit (A : Atlas u G) (x y : V) (B : List V) (input : Pairs V)
    (R U Z W : List V) : Prop where
  left : g.role x = .plus
  right : g.role y = .plus
  diff : root u x ≠ root u y
  edge : G.edge x y
  saved : Local A
  marks : Marks A
  data : Real A B input
  listed : (path A x y).Perm ((R++U)++(Z++W))

theorem extendStep {J T : List V} {k : Nat} (hist : Steps input b₀ B k)
    (s : ParityPeel.Labels B N B' N' D E U W J T H R Z)
    (a : AP1 B (R++Z) input) : Steps input b₀ B' (k+1) := by
  induction hist with
  | stop => exact .next s a (.stop _)
  | next t q _ ih => exact .next t q (ih s a)

variable (h : Hit A x y B input R U Z W)
  (z : Slots d B' N' H R Z p old new)
include h

include z in
theorem projected (allReal : ParityBud.ends input ⊆ B++N) : AP1 B (R++Z) input := by
  apply ParitySenderReal.project (ap1 h.left h.right h.diff h.data)
  intro i hi
  have real := allReal hi
  have nd := (List.nodup_append.mp (List.nodup_append.mp z.labels.nd).1).2.2
  have off : i ∉ U++W := fun e => nd i (List.mem_append.mpr (.inl real)) i e rfl
  rw [h.listed.mem_iff]
  simp only [List.mem_append] at off ⊢
  grind

variable [DecidableEq K] [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q]

omit [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q] in
theorem matching : Unique G (fun i => i ∈ (R++U)++(Z++W)) :=
  ParityBRUnique.retype (fun _ => h.listed.mem_iff)
    (ap3 h.left h.right h.diff h.edge h.saved).2

include z
theorem prepare :
    ParityAugPrice.Plan d M B N B' N' H D E U W R Z
      (old.map p) (reserved d.S p (R++U) (Z++W) new) := by
  have bd := board h.left h.right h.diff h.saved h.marks z h.listed
  have nz := minor h.left h.right h.diff h.edge h.saved d
    (ParityConnectLabels.support z.labels M) h.listed
  exact sizePlan bd nz.1

variable (base : Basis B₀ rs B) (rep : Represents B₀ rs B N (D++U) (E++W) M K₀)
include base rep
theorem round (allReal : ParityBud.ends input ⊆ B++N) :
    ParityRound.Output d B₀ rs M B N B' N' D E U W R Z
      (old.map p) (reserved d.S p (R++U) (Z++W) new) ∧
    AP1 B (R++Z) input ∧ defect B input = defect B' input + 2 := by
  have one := projected h z allReal
  have plan := prepare h z
  exact ⟨ParityRound.augment d plan base rep (matching h),one,decrease plan.labels one⟩

omit z in
theorem ready {original padding sol rem : Pairs V} {pen : Q} {w : V × V → Q} {k : Nat}
    (keys : d.cs = old++new)
    (part : (original++padding).Perm (sol++rem))
    (lines : ∀ j ∈ d.cs, ∀ e ∈ original++padding, d.S j e.1 = d.S j e.2)
    (prices : ∀ e ∈ original++padding, ParityPivotDual.col (B++(D++U)) d.h e.1 +
      ParityPivotDual.col (B++(D++U)) d.h e.2 = extend padding w pen e)
    (z₀ : Slots d (ends sol) (ends rem) H R Z p old new)
    (inputEq : input = original++padding)
    (hr : rs.Nodup) (hist : Steps (original++padding) b₀ B k) :
    ∃ c : Candidate V F Q C, ParityFinish.Ready B₀ rs original padding w pen b₀ (k+1) c := by
  subst input
  have allReal : ends (original++padding) ⊆ B++N := by
    apply List.Perm.subset
    apply (ends_perm part).trans
    rw [ends_append]
    exact z₀.labels.live
  have bd := board h.left h.right h.diff h.saved h.marks z₀ h.listed
  have final := ParityConnectLast.closing bd keys part lines prices
  obtain ⟨out,ap,_⟩ := round h z₀ base rep allReal
  have pl := prepare h z₀
  obtain ⟨cert⟩ := ParityClose.certificate d pl final out
  have chain := extendStep hist pl.labels ap
  obtain ⟨_,_,b⟩ := ParityFinish.assemble hr chain cert _ (List.Perm.refl _)
  exact ⟨_,b⟩

#print axioms extendStep
#print axioms projected
#print axioms matching
#print axioms prepare
#print axioms round
#print axioms ready
end ParitySenderClose
