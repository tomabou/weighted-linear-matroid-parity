import LiveEnds
import SidonStep
import EdgeStep

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The input roles, exposed outputs and sender shift of an immediate
contraction after the next price movement. -/
namespace ContactStep
open Lean.Grind ParityCode ParityPrice ParityGrowthSolve ParityBud
  ParityCollision ImmReady ImmBuild ParityGuard ImmPanel ParityDial

variable {F P : Type} (u : Input F P) [Field F] [IntModule P] [LE P] [DecidableEq F]
  [DecidableLE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  [DecidableEq P] (sc : Scalars P)
  {t : ParityInit.Table Nat F} {z : Result P} {r g a : Nat} (b : Ready u t z r g a)
  (v : ParityPriceEvent.Valid u sc t) (w : Certificate u sc t z)
  (out : ParityGrowthSolve.run u sc t = some z)
  {x : Lex P} (f : Fired (ParityClipRay.setup (ImmPanel.valid u sc b v w out)
    (ImmDial.signs u sc b v w out)) x)

theorem receiver : let p := panel u sc b v w out
    ∀ y r', p.g.role y = .plus → p.units.prev (p.g.block y) = some r' →
      ∀ j ∈ p.atlas.I y, p.g.role j = .minus := by
  intro p y r' sy par j mem
  have d := ImmPanel.patch u sc b v w out
  have by' : p.g.block y = y/2 := (ImmAtlas.cast d sy).1
  rw [by'] at par
  change z.forest.parent (y/2) = some r' at par
  change j ∈ [ImmAtlas.input z.forest g (D u) (y/2)] at mem
  rw [List.mem_singleton] at mem
  subst j
  rw [ImmAtlas.input]
  split
  · exact ImmFrame.budRole _ _ _ _ _ _
  obtain ⟨hy,sn,eq,_⟩ := w.law.ok _ _ par
  have m := (ParityGrowth.live_iff u (z.forest.gate (y/2))).mpr (eq.symm ▸ hy)
  refine (ImmFrame.realRole u t z g a _ _ m).trans ?_
  simp [ParityGrowth.frame,eq,hy,sn,par]

theorem exposed : let p := panel u sc b v w out
    ∀ y, p.g.role y = .plus → ∀ i ∈ p.atlas.J y, i ∈ ends (lines u) → i ≠ g →
      p.g.role i = .plus := by
  intro p y sy i mem hi ne
  have nt : i ≠ T u := (ImmAtlas.old (ImmPanel.patch u sc b v w out) hi).1
  change i ∈ ImmAtlas.output (T u) g a y at mem
  have eq : i = y := by
    unfold ImmAtlas.output at mem
    split at mem <;> simp only [List.mem_cons,List.not_mem_nil] at mem <;> grind only
  exact eq.symm ▸ sy

theorem output : let p := panel u sc b v w out
    ∀ y, p.g.role y = .plus → ∀ i ∈ p.atlas.J y, ∀ j, p.g.block i ≠ p.g.block j →
      (EdgeStep.graph f).edge i j → p.g.role i = .plus := by
  intro p y sy i hi j ne e
  by_cases old : p.graph.edge i j
  · exact ((p.atlas.output y sy).2 i hi).2 j ne old
  have conv := EdgeStep.gain (ImmPanel.valid u sc b v w out) f i j ne e old
  rcases (((EdgeStep.dual f).edge i j).mp e).1 with ⟨_,_,nz⟩|⟨_,_,nz⟩
  · obtain ⟨li,_,_,ig,_⟩ := LiveEnds.details u sc b v w out f i j nz ne conv
    exact exposed u sc b v w out y sy i hi li ig
  · have rev : Converging p.g j i := by unfold Converging at conv ⊢; grind only
    obtain ⟨_,li,_,_,ig⟩ := LiveEnds.details u sc b v w out f j i nz (Ne.symm ne) rev
    exact exposed u sc b v w out y sy i hi li ig

theorem shift : let p := panel u sc b v w out
    ∀ i j, Strong p.g i j → (EdgeStep.graph f).edge i j →
      p.units.value (p.g.h i) + p.units.value (p.g.h j) =
        ParityPriceRead.read (ParityPriceOffset.tiny sc) ((z.time+x)+(z.time+x)) := by
  intro p i j s e
  have d := ImmPanel.patch u sc b v w out
  have eq := EdgeStep.outer (ImmPanel.valid u sc b v w out) f i j s.1 e
  have hi : p.g.h i = z.h i := d.height i (ImmAtlas.live d s.2.1)
  have hj : p.g.h j = z.h j := d.height j (ImmAtlas.live d s.2.2)
  rw [hi,hj]
  exact (SidonStep.transfer u sc b w x i j s eq).2

#print axioms receiver
#print axioms exposed
#print axioms output
#print axioms shift
end ContactStep
