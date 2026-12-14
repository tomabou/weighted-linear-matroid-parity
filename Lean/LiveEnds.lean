import ParityImmRun
import ReadyClip

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Outside contacts on the advanced matrix of the first immediate
contraction. Convergence excludes the bud and gate. The contact identity
at the tip would make its old role a sender, contradicting freshness. -/
namespace LiveEnds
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

include f

theorem details (i j : Nat)
    (nz : nextMatrix (panel u sc b v w out) (ImmDial.config u t z r g a) x i j ≠ 0)
    (ext : Outside (front u t z r g a) i j) (conv : Converging (front u t z r g a) i j) :
    i ∈ ends (lines u) ∧ j ∈ ends (lines u) ∧ i/2 ≠ j/2 ∧ i ≠ g ∧ j ≠ g := by
  obtain ⟨hi,hj,_,_,entry⟩ := ReadyClip.holds (ImmPanel.valid u sc b v w out) f i j nz
  obtain ⟨ci,cj⟩ := entry.contact ext
  have ok (n : Nat) (m : n ∈ t.B++t.N ∨ n = T u ∨ n = D u)
      (c : ImmSpeed.velocity u t z g a (t.B++[row u t r]) n = (front u t z r g a).role n)
      (nm : (front u t z r g a).role n ≠ .minus) : n ∈ ends (lines u) ∧ n ≠ g := by
    have ng : n ≠ g := by
      rintro rfl
      exact nm ((ImmFrame.realRole u t z _ a _ _ b.data.memG).trans b.data.sg)
    refine ⟨?_,ng⟩
    rcases m with h|e|e
    · exact v.part.mem_iff.mpr h
    · rw [ImmSpeed.velocity,if_pos (.inl e)] at c
      exact ParityGrowth.live u t.B z.h z.forest n ((ImmFrame.sender u _ _ _ _ _ _).mp c.symm)
    · subst n
      exact (nm (ImmFrame.budRole _ _ _ _ _ _)).elim
  change i ∈ t.B++([row u t r]++[]) at hi
  change j ∈ t.N++([col u t r]++[]) at hj
  simp only [List.append_nil,List.mem_append,List.mem_singleton,row,col] at hi hj
  unfold Converging at conv
  obtain ⟨li,ig⟩ := ok i (by rw [List.mem_append]; grind) ci (by grind)
  obtain ⟨lj,jg⟩ := ok j (by rw [List.mem_append]; grind) cj (by grind)
  refine ⟨li,lj,?_,ig,jg⟩
  intro eq
  apply ext
  rw [front,ImmFrame.names _ _ _ _ _ _ _ li,ImmFrame.names _ _ _ _ _ _ _ lj,eq]

theorem live (i j : Nat)
    (nz : nextMatrix (panel u sc b v w out) (ImmDial.config u t z r g a) x i j ≠ 0)
    (ext : Outside (front u t z r g a) i j) (conv : Converging (front u t z r g a) i j) :
    i ∈ ends (lines u) ∧ j ∈ ends (lines u) ∧ i/2 ≠ j/2 := by
  obtain ⟨li,lj,ne,_,_⟩ := details u sc b v w out f i j nz ext conv
  exact ⟨li,lj,ne⟩

#print axioms details
#print axioms live
end LiveEnds
