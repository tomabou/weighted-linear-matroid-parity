import ParityImmRun

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The new price increment need not have an integer reading. For a
collision, the *sum* of the two old readings is determined by that
increment and the previous clock. Thus the old forest still suffices
to distinguish the unordered pair. -/
namespace SidonStep
open Lean.Grind ParityCode ParityGuard ParityPrice ParityGrowthSolve
  ParityGrowthWave ParityPriceOffset ImmReady ImmPanel

variable {F P : Type} (u : Input F P) [Field F] [IntModule P] [LE P] [DecidableEq F]
  [DecidableLE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  [DecidableEq P] (sc : Scalars P)
  {t : ParityInit.Table Nat F} {z : Result P} {r g a : Nat} (b : Ready u t z r g a)
  (w : Certificate u sc t z) (x : Lex P)

include b w
theorem transfer (i j : Nat) (s : Strong (front u t z r g a) i j)
    (e : (advance (front u t z r g a) x).h i + (advance (front u t z r g a) x).h j = 0) :
    Strong (ParityGrowth.frame u t.B z.h z.forest) i j ∧
      ParityPriceRead.read (tiny sc) (z.h i + z.time) +
        ParityPriceRead.read (tiny sc) (z.h j + z.time) =
        ParityPriceRead.read (tiny sc) ((z.time+x)+(z.time+x)) := by
  obtain ⟨ne,si,sj⟩ := s
  have pi := (ImmFrame.sender u t z g a (t.B++[ImmBuild.row u t r]) i).mp si
  have pj := (ImmFrame.sender u t z g a (t.B++[ImmBuild.row u t r]) j).mp sj
  have hi := ParityGrowth.live u t.B z.h z.forest i pi
  have hj := ParityGrowth.live u t.B z.h z.forest j pj
  rw [Outside,front,ImmFrame.names _ _ _ _ _ _ i hi,ImmFrame.names _ _ _ _ _ _ j hj] at ne
  refine ⟨⟨ne,pi,pj⟩,?_⟩
  simp only [advance,si,sj,move] at e
  rw [front,ImmFrame.effective u b _ i hi,ImmFrame.effective u b _ j hj] at e
  obtain ⟨_,di⟩ := combine _ (w.whole.values i) w.whole.time
  obtain ⟨_,dj⟩ := combine _ (w.whole.values j) w.whole.time
  have d := ParityPriceRead.add _ di dj
  rw [show (z.h i + z.time) + (z.h j + z.time) = (z.time+x)+(z.time+x) by grind] at d
  rw [ParityPriceRead.decode _ di,ParityPriceRead.decode _ dj,ParityPriceRead.decode _ d]

theorem unique (i j k l : Nat) (s : Strong (front u t z r g a) i j)
    (s' : Strong (front u t z r g a) k l)
    (e : (advance (front u t z r g a) x).h i + (advance (front u t z r g a) x).h j = 0)
    (e' : (advance (front u t z r g a) x).h k + (advance (front u t z r g a) x).h l = 0) :
    i = k ∧ j = l ∨ i = l ∧ j = k := by
  obtain ⟨⟨ij,si,sj⟩,d⟩ := transfer u sc b w x i j s e
  obtain ⟨⟨kl,sk,sl⟩,d'⟩ := transfer u sc b w x k l s' e'
  exact ParitySender.sidon
    (ParityUnits.forest (ParityGrowth.units (book u sc w.whole w.form) w.law))
    si sj sk sl ij kl (d.trans d'.symm)

#print axioms transfer
#print axioms unique
end SidonStep
