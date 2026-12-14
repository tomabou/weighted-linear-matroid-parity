import PortCueAlgebra

/-! Incomparable cues are interchangeable without changing
even the private representation of the matrix or the guard bits. -/
namespace PortCue
open Lean.Grind FiveStore
open PortChart.Exit.Sweeper (Cue Plays)
set_option maxHeartbeats 1300000
set_option maxRecDepth 5200
set_option linter.unusedSectionVars false
variable {F : Type} {a b e : Cue} {s u v z : Store F} {i j r d : Nat}
variable [Field F] [DecidableEq F]

theorem safeStay (m : Sparse F) (α : F) (h : Avoid a b) :
    Safe (push m a.donor [a.target] (impulse a α)) b.donor [b.target] ↔
    Safe m b.donor [b.target] := by
  simp [Safe,push,h.donor.symm,h.target.symm]

theorem outside (h : step s (a.code F)=some u) (row : i≠a.target) (col : j≠a.target) :
    eval u i j=eval s i j := by
  rw [step_exact h]
  cases ha : a.column <;>
    simp only [Cue.code,StencilGraft.op,ha,Bool.false_eq_true,ite_false,ite_true,dense,
      rowCoeff,colCoeff,List.mem_singleton,ite_eq_right row,ite_eq_right col] <;> grind

theorem ballotStay (h : step s (a.code F)=some u) (ab : Avoid a b) :
    ballot u b ↔ ballot s b := by
  have l : Safe u.left b.donor [b.target] ↔ Safe s.left b.donor [b.target] := by
    rw [(literal.mp h).2]
    unfold insert
    split
    · exact Iff.rfl
    exact safeStay _ _ ab
  have r : Safe u.right b.donor [b.target] ↔ Safe s.right b.donor [b.target] := by
    rw [(literal.mp h).2]
    unfold insert
    split
    · exact safeStay _ _ ab
    exact Iff.rfl
  unfold ballot
  rw [l,r,outside h ab.stem.symm ab.donor.symm,outside h ab.donor.symm ab.stem.symm]

theorem scalarStay (h : step s (a.code F)=some u) (ab : Avoid a b) :
    scalar u b=scalar s b := by
  unfold scalar
  rw [outside h ab.stem.symm ab.target.symm,outside h ab.target.symm ab.stem.symm,
    outside h ab.stem.symm ab.donor.symm,outside h ab.donor.symm ab.stem.symm]

theorem interchange (ab : Avoid a b) (ba : Avoid b a)
    (aa : step s (a.code F)=some u) (bb : step u (b.code F)=some z) :
    ∃ v,step s (b.code F)=some v ∧ step v (a.code F)=some z := by
  have x := literal.mp aa
  have y := literal.mp bb
  let v := insert s b (scalar s b)
  have first : step s (b.code F)=some v :=
    literal.mpr ⟨(ballotStay aa ab).mp y.1,rfl⟩
  refine ⟨v,first,literal.mpr ⟨(ballotStay first ba).mpr x.1,?_⟩⟩
  rw [y.2,scalarStay aa ab,x.2,scalarStay first ba]
  exact insertComm s ab ba _ _

#print axioms safeStay
#print axioms outside
#print axioms ballotStay
#print axioms scalarStay
#print axioms interchange

end PortCue
