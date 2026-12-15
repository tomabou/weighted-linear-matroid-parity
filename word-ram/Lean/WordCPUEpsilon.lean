import WordCPUUniform
import WordCPURealEnvelope

namespace WordAudit.Clock.Agenda.Send.High.Grid
open Lean.Grind WordRAM Ordinary Native ParityCode
open WordRelative.Source (Full)
set_option maxRecDepth 13000
set_option maxHeartbeats 1600000

/-- An ordinary real-exponent formulation of the uniform fixed-program
specification. A zero-row or zero-column instance retains unit lower
floors in the cost bound. -/
def EpsilonUniform (d : Nat) (ε : ℝ) :=
  ∃ (prog : List Code) (bits : Nat→Nat) (Cword Ctime : Nat),
    (∀ n, logUnit n≤bits n ∧ bits n≤Cword*logUnit n) ∧
    ∀ (F : Type) [Lean.Grind.Field F] [DecidableEq F] [Fintype F] (m g : Nat)
      (A : Nat→Nat→F) (w : Nat→Int),
      Full (integerInput m g A w) →
      (∀ i<g,(w i).natAbs≤(2*g+2)^d) →
      let u := integerInput m g A w
      let C := finiteCodec F
      let I := rom (bits u.n) C u w
      ∃ ans t,Run C I prog (cold C I) (.finish ans) t ∧
        u.right (reveal ans) ∧
        (t:ℝ) ≤ ((Ctime*max 1 m:Nat):ℝ)*((max 1 u.n:Nat):ℝ)^((5:ℝ)/2+ε)

theorem Uniform.epsilon {k d:Nat} {ε:ℝ} (hk:0<k)
    (eps:1/(2*(k:ℝ))≤ε) (solver:Uniform k d):EpsilonUniform d ε := by
  obtain ⟨prog,bits,Cword,Ctime,width,run⟩:=solver
  refine ⟨prog,bits,Cword,Ctime,width,?_⟩
  intro F f eq finite m g A w full bound u C I
  obtain ⟨ans,t,result,optimal,charge⟩:=run F m g A w full bound
  refine ⟨ans,t,result,optimal,?_⟩
  exact WordRAM.WordTime.realEpsilon hk ((Nat.zero_lt_succ 0).trans_le (le_max_left 1 u.n)) eps charge

theorem epsilon_from_power (d:Nat) (ε:ℝ) (h:0<ε) (power:∀k,0<k→Uniform k d):
    EpsilonUniform d ε := by
  obtain ⟨k,hk,eps⟩:=WordRAM.WordTime.chooseTuning ε h
  exact (power k hk).epsilon hk eps

#print axioms Uniform.epsilon
#print axioms epsilon_from_power
end WordAudit.Clock.Agenda.Send.High.Grid
