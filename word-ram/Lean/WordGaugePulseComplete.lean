import WordGaugePulseFinish
import WordCPUColdLayout

namespace WordBootComputedArm
open Lean.Grind WordRAM Native Ordinary ParityCode
open WordRelative.Source
open RollKernel (Recipe)
open WordRAM.FieldCPU.Joined (Exits)
set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

/-- Actual small-input native executions, plus the source-specific entry
    limb for larger even legal instances. No positive-dimension assumption. -/
theorem complete {k:Nat} (a : Recipe .rect (2*k) (4*k+1)) (ex:Exits)
    (resume stop:Nat) (back:List Code) (d A padding m g:Nat)
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] [Fintype F]
    (M:Nat→Nat→F) (w:Nat→Int) (hk:0<k)
    (full:Full (integerInput m g M w))
    (bound:∀i<g,(w i).natAbs≤(2*g+2)^d):
    let u:=integerInput m g M w
    let b:=bits a ex resume stop [] d u.n+(bits a ex resume stop back d u.n+padding)
    let C:=finiteCodec F
    let I:=rom b C u w
    let prog:=WordBootComputed.program a ex resume stop back
    (u.Legal → m%2=0 → 4≤m → entryLimb a d A C I prog rational u) →
    ∃o p,Run C I prog (cold C I) (.finish o) p ∧ u.right (reveal o) ∧
      p^(2*k)≤(fullFactor a d A*max 1 m)^(2*k)*(max 1 u.n)^(5*k+1):=by
  intro u b C I prog large
  let e:=bits a ex resume stop [] d u.n+padding
  have h:b=bits a ex resume stop back d u.n+e:=by unfold b e;omega
  refine finishCore (prog:=prog) (C:=C) (I:=I) (sc:=rational) a d A hk full ?_ ?_ ?_ large
  all_goals unfold I; rw [h]
  · exact (smallWide a ex resume stop back d m g e M w full bound).1
  · exact (smallWide a ex resume stop back d m g e M w full bound).2.1
  · exact (smallWide a ex resume stop back d m g e M w full bound).2.2

#print axioms complete
end WordBootComputedArm

