import UnitStep
import PortStep
import ContactStep
import MarksStep
import HitStep

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Form a fresh, valid exploration panel from the exact result of the
singleton correction. The choice of K is a witness to representation
only. The rescan, including its list of candidate positions, omits it. -/
namespace Renew
open Lean.Grind ParityCode ParityPrice ParityGrowthSolve ParityBud
  ParityCollision ImmReady ImmBuild ParityGuard ParityDial ParityExplore

variable {F P : Type} (u : Input F P) [Field F] [IntModule P] [LE P] [DecidableEq F]
  [DecidableLE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  [DecidableEq P] (sc : Scalars P)
  {t : ParityInit.Table Nat F} {z : Result P} {r g a : Nat} (b : Ready u t z r g a)
  (v : ParityPriceEvent.Valid u sc t) (w : Certificate u sc t z)
  (out : ParityGrowthSolve.run u sc t = some z)
  {x : Lex P} (f : Fired (ParityClipRay.setup (ImmPanel.valid u sc b v w out)
    (ImmDial.signs u sc b v w out)) x)

noncomputable def panel : Panel F (Lex P) where
  B := t.B
  N := t.N
  D := [row u t r]
  E := [col u t r]
  U := []
  W := []
  M := nextMatrix (ImmPanel.panel u sc b v w out) (ImmDial.config u t z r g a) x
  K := Classical.choose f.rep
  g := UnitStep.frame f
  units := UnitStep.units (ImmPanel.valid u sc b v w out) f
  graph := EdgeStep.graph f
  atlas := UnitStep.atlas (ImmPanel.valid u sc b v w out) f _
    (ContactStep.shift u sc b v w out f) (ContactStep.output u sc b v w out f)
    (ContactStep.receiver u sc b v w out)
  dual := EdgeStep.dual f
  pts := ImmPanel.pts u g

theorem valid : Valid u (panel u sc b v w out f) := by
  have ok := ImmPanel.valid u sc b v w out
  let p := panel u sc b v w out f
  obtain ⟨loc,marks⟩ := MarksStep.preserve (ImmPanel.patch u sc b v w out)
    p.atlas rfl rfl rfl rfl rfl rfl (PortStep.paths u sc b v w out f)
      (PortStep.cover u sc b v w out f)
  refine ⟨ok.part,ok.nd,?_,ok.live,rfl,ok.confined,loc,marks,?_,Classical.choose_spec f.rep⟩
  · intro i j nz
    obtain ⟨a₁,a₂,_⟩ := ReadyClip.holds ok f i j nz
    exact ⟨a₁,a₂⟩
  · exact UnitStep.real ok f _ (ContactStep.shift u sc b v w out f)
      (ContactStep.output u sc b v w out f) (ContactStep.receiver u sc b v w out)

theorem roots (i : Nat) :
    ParitySenderTrack.root (panel u sc b v w out f).units i =
      ParitySenderTrack.root (ImmPanel.panel u sc b v w out).units i :=
  UnitStep.root (ImmPanel.valid u sc b v w out) f i

theorem sides :
    let p := panel u sc b v w out f
    ∀ i j, p.M i j ≠ 0 → p.g.pos i = true ∧ p.g.pos j = false := by
  intro p i j nz
  obtain ⟨_,_,s,t',_⟩ := ReadyClip.holds (ImmPanel.valid u sc b v w out) f i j nz
  exact ⟨s,t'⟩

theorem opens :
    let p := panel u sc b v w out f
    ¬ Closed p.g p.M := by
  intro p closed
  obtain ⟨i,j,cand,time,nz⟩ := f.time.1.resolve_left
    (by change ¬ ParityProgressNext.limit ([] : List (Lex P)) (x + x)
        simp [ParityProgressNext.limit])
  have ok := ImmPanel.valid u sc b v w out
  have sep := (ReadyClip.tight ok f i j nz cand.1).mpr ((converging_time cand.2.2).2.mp time)
  rw [ParityProgressNext.separate (fun k hk h => Bool.eq_false_iff.mpr
    (fun e => cand.1 (ok.confined k hk i j h e)))] at sep
  apply nz
  apply closed i j cand.1 cand.2.2
  let prev := ImmPanel.panel u sc b v w out
  let s := ParityClipRay.setup ok (ImmDial.signs u sc b v w out)
  change ParityProgressWitness.height prev.dual.S prev.dual.cs (s.ray.vert x) (s.ray.cut x) i +
    ParityProgressWitness.height prev.dual.S prev.dual.cs (s.ray.vert x) (s.ray.cut x) j = 0
  unfold ParityProgressWitness.height
  grind

#print axioms valid
#print axioms roots
#print axioms sides
#print axioms opens
end Renew
