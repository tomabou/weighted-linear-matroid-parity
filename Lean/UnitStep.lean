import Reprice
import EdgeStep

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Read the same units in the actual dual coordinates of the updated
table. Only senders need a common displacement. The mixed edges used
by parents are certified on the new graph. -/
namespace UnitStep
open Lean.Grind ParityExplore ParityDial ParityCode ParityBud ParityGuard
  ParityProgressWitness ParityUnits ParitySenderTrack ParityCollision
variable {F P Q : Type} [Field F] [DecidableEq F] [IntModule Q] [LE Q] [LT Q]
  [DecidableEq Q] [DecidableLE Q] [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q]
  {u : Input F P} {p : Panel F Q} {d : Settings Q} {r : Setup u p d} {x : Q}

def frame (_f : Fired r x) : Frame Nat Nat Q :=
  {p.g with h := height p.dual.S p.dual.cs (r.ray.vert x) (r.ray.cut x)}

variable (v : Valid u p) (f : Fired r x)

omit [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q] in
include v in
theorem live : ∀ i, (frame f).role i = .plus → i ∈ p.pts := v.live

omit [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q] in
include v in
theorem displacement (i : Nat) (s : p.g.role i = .plus) :
    (frame f).h i = p.g.h i - x := by
  have eq := r.ray.speed x f.pos i
  rw [←r.cuts,r.geom.visible i (v.live i s) s,move] at eq
  exact eq

def units (v : Valid u p) (f : Fired r x) : Units (frame f) Nat :=
  Reprice.changed p.units x rfl rfl (displacement v f)

omit [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q] in
theorem price (i : Nat) (s : p.g.role i = .plus) :
    (units v f).value ((frame f).h i) = p.units.value (p.g.h i) :=
  Reprice.price (g':=frame f) p.units x rfl rfl (displacement v f) i s

omit [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q] in
theorem root (i : Nat) : ParitySenderTrack.root (units v f) i =
    ParitySenderTrack.root p.units i :=
  Reprice.changed_root (g':=frame f) p.units x rfl rfl (displacement v f) i


variable (k : Int)
  (shift : ∀ i j, Strong p.g i j → (EdgeStep.graph f).edge i j →
    p.units.value (p.g.h i) + p.units.value (p.g.h j) = k)
  (output : ∀ y, p.g.role y = .plus → ∀ i ∈ p.atlas.J y, ∀ j,
    p.g.block i ≠ p.g.block j → (EdgeStep.graph f).edge i j → p.g.role i = .plus)
  (receiver : ∀ y r', p.g.role y = .plus → p.units.prev (p.g.block y) = some r' →
    ∀ j ∈ p.atlas.I y, p.g.role j = .minus)

include v receiver in
theorem parent (y a : Nat) (sy : p.g.role y = .plus)
    (e : p.units.prev (p.g.block y) = some a) :
    (EdgeStep.graph f).edge a (p.atlas.gate y) := by
  obtain ⟨pos,depth⟩ := p.units.parent _ _ sy e
  obtain ⟨mem,edge,loc⟩ := p.atlas.input _ _ sy e
  have outside : Outside p.g a (p.atlas.gate y) := by
    intro h
    have same := h.trans (loc _ mem).1
    rw [same] at depth
    omega
  exact (EdgeStep.mixed v f _ _ outside pos (receiver y a sy e _ mem)).mpr edge

def atlas : Atlas (units v f) (EdgeStep.graph f) where
  J := p.atlas.J
  I := p.atlas.I
  gate := p.atlas.gate
  rev := EdgeStep.rev f
  shift := k
  tight := by
    intro i j strong edge
    rw [price v f i strong.2.1,price v f j strong.2.2]
    exact shift i j strong edge
  output := by
    intro y sy
    obtain ⟨mem,internal⟩ := p.atlas.output y sy
    exact ⟨mem,fun i hi => ⟨(internal i hi).1,output y sy i hi⟩⟩
  input := by
    intro y a sy e
    obtain ⟨mem,_,loc⟩ := p.atlas.input y a sy e
    refine ⟨mem,parent v f receiver y a sy e,?_⟩
    intro j hj
    obtain ⟨same,missing,old⟩ := loc j hj
    refine ⟨same,missing,?_⟩
    intro i si out edge piece eq
    have orig := (EdgeStep.mixed v f i j out si (receiver y a sy e j hj)).mp edge
    obtain ⟨allowed,tie⟩ := old i si out orig piece eq
    exact ⟨allowed,by rw [price v f i si];exact tie⟩
  listed := p.atlas.listed

theorem real : ParitySenderReal.Real (atlas v f k shift output receiver) p.B (lines u) :=
  ⟨v.real.nd,v.real.owner,v.real.rootLine,v.real.full⟩

#print axioms live
#print axioms displacement
#print axioms price
#print axioms root
#print axioms parent
#print axioms real
end UnitStep
