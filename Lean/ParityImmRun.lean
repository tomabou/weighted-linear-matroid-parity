import ParityImmNeutral
import ParityImmDial
import ParityEncounter

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Price movement and correction using only executable data. -/
namespace ImmRun
open Lean.Grind ParityCode ParityPrice ParityGrowthSolve ParityPricePlain
  ParityPriceMotion ParityBud ParityPad ParityCollision ParityBridge ImmReady
  ParityNonzero ImmBuild ParityGrowthWave ParityGuard ImmPanel ParityDial
  ParityClipRay ParityLocalMeter ParityDefect ParityEncounter ParityGrowthFork

variable {F P : Type} (u : Input F P) [Field F] [IntModule P] [LE P] [DecidableEq F]
  [DecidableLE P] [DecidableEq P] (sc : Scalars P)
  (t : ParityInit.Table Nat F) (z : Result P)

def width (r g a : Nat) :=
  let d := ImmDial.config u t z r g a
  let xs := (t.B++[row u t r])++(t.N++[col u t r])
  let j := build (front u t z r g a) (table u t r g a) xs d.buds (pts u g) [] d.fee d.other
  (measured j).1.map (scalars sc).half

structure Move (F P : Type) where
  x : Lex P
  M : Nat → Nat → F
  h : Nat → Lex P
  q : Nat → Lex P

def update (r g a : Nat) (x : Lex P) : Move F P where
  x := x
  M := ParityProgressStep.clip (front u t z r g a) (table u t r g a) [D u] (pts u g) (x+x)
  h := along (ImmDual.height (physical u t z.h z.time) (T u) (D u) g)
    (ImmSpeed.vert u t z g a) x
  q := along (ImmDual.prices (fun _ => z.time) g) (fun _ => .minus) x

def perform :=
  let r := ImmData.parent z
  let g := ImmData.gate z
  let a := ImmData.child z
  (width u sc t z r g a).map (update u t z r g a)

def run :=
  match ParityEncounter.run u sc with
  | .merge t z => if immediate z then perform u sc t z else none
  | _ => none

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {t z}

def Checked (h : Pending u sc t z) (m : immediate z = true) (y : Move F P) : Prop :=
  let b := ready u sc h.1 h.2.2.2 m
  let p := panel u sc b h.1 h.2.2.2 h.2.2.1
  let s := setup (ImmPanel.valid u sc b h.1 h.2.2.2 h.2.2.1)
    (ImmDial.signs u sc b h.1 h.2.2.2 h.2.2.1)
  let prev := ParityGrowthLift.panel u sc h.1 h.2.2.2
  let A := ends (lines u)
  ParityFrontierRound.Fold A prev p ∧
    ParityFrontierRound.budget p A < ParityFrontierRound.budget prev A ∧
    ParityExplore.Valid u p ∧ ParityExplore.meet p = none ∧ ParityExplore.discover p = none ∧
    ParityBud.schur p.M (row u t (ImmData.parent z)) (col u t (ImmData.parent z)) = t.M ∧
    Fired s y.x ∧ y.M = nextMatrix p
      (ImmDial.config u t z (ImmData.parent z) (ImmData.gate z) (ImmData.child z)) y.x ∧
    y.h = s.ray.vert y.x ∧ y.q = s.ray.cut y.x

theorem complete (even : u.m%2 = 0) (h : Pending u sc t z) (m : immediate z = true) :
    ∃ y, perform u sc t z = some y ∧ Checked u sc h m y := by
  let b := ready u sc h.1 h.2.2.2 m
  obtain ⟨x,hx,fired⟩ := ImmDial.next u sc b h.1 h.2.2.2 h.2.2.1 even h.2.1
  have f : ParityFrontierRound.Fold (ends (lines u)) (ParityGrowthLift.panel u sc h.1 h.2.2.2)
      (panel u sc b h.1 h.2.2.2 h.2.2.1) :=
    .clear (ImmNeutral.coarser u sc b h.1 h.2.2.2 h.2.2.1) (miss u sc b h.1 h.2.2.2 h.2.2.1)
  have lt := ParityFrontierRound.merge (nd u) (ParityGrowthLift.meet u sc h.1 h.2.2.2) f
  refine ⟨update u t z (ImmData.parent z) (ImmData.gate z) (ImmData.child z) x,?_,f,lt,
    ImmPanel.valid u sc b h.1 h.2.2.2 h.2.2.1,miss u sc b h.1 h.2.2.2 h.2.2.1,
    neutral u sc b h.1 h.2.2.2 h.2.2.1,(rep u b sc h.1).2.2,fired,rfl,rfl,rfl⟩
  change width u sc t z (ImmData.parent z) (ImmData.gate z) (ImmData.child z) = some x at hx
  simp only [perform,hx,Option.map_some]

theorem from_input (e : ParityEncounter.run u sc = .merge t z) (m : immediate z = true) :
    ∃ (h : Pending u sc t z) (y : Move F P), run u sc = some y ∧ Checked u sc h m y := by
  have h := ParityEncounter.progress u sc
  rw [e] at h
  have even : u.m%2 = 0 := by
    apply Classical.byContradiction
    intro ne
    rw [ParityEncounter.run,if_pos (show u.m%2=1 by omega)] at e
    contradiction
  have pre : Pending u sc t z := h.1
  obtain ⟨y,a,b⟩ := complete u sc even pre m
  exact ⟨pre,y,by simpa only [run,e,m,↓reduceIte] using a,b⟩

#print axioms complete
#print axioms from_input
end ImmRun
