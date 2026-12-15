import WordCPUEpsilon
import WordCPUProvider
namespace WordAudit.Clock.Agenda.Send.High.Grid
open Lean.Grind WordRAM Ordinary Native ParityCode
open RollKernel (Recipe)
open WordAudit.Sweep
set_option linter.unusedSectionVars false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
open StencilPort (header)

/-- A single marked arm, with fixed length under relocation, must serve
every field and every legal instance in the nontrivial branch. The arm
and bound must be chosen before the inputs. -/
def HasMarked {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (d : Nat) : Prop :=
  ∃ (g : Design) (marked : Nat→Nat→List Code) (A₀ : Nat), g.d=d ∧
    (∀p pc,(marked p pc).length=(marked p 0).length) ∧
    ∀ (F:Type) [Lean.Grind.Field F] [DecidableEq F] [Fintype F] (m cols:Nat)
      (M:Nat→Nat→F) (w:Nat→Int),
      (∀i<cols,(w i).natAbs≤(2*cols+2)^g.d) →
      let p:=stationed a (loadedSeed a g) marked
      let u:=integerInput m cols M w
      let b:=markedWidth a g marked A₀ u.n
      let C:=finiteCodec F
      let I:=rom b C u w
      let W:=(u.n+2)^g.d
      u.Legal → m%2=0 → 4≤m →
      Marked a C I.weights (binary a p) rational u (loopHead a p) (WordRenewRoom.cap u W) A₀ marked

theorem HasMarked.uniform {k d : Nat} {a : Recipe .rect (2*k) (4*k+1)}
    (hk : 0<k) (arm : HasMarked a d) : Uniform k d := by
  obtain ⟨g,marked,A₀,eq,shape,handler⟩ := arm
  subst d
  exact (piecesOfMarked a g marked A₀ shape handler).uniform hk

/-- Conditional solely on the explicit marked-arm implementation.
There is no assumption of a powered bound or of an external search oracle. -/
theorem epsilon_from_marked (d : Nat) (ε : ℝ) (h : 0<ε)
    (supply : ∀ k : Nat, 0<k → ∀ a : Recipe .rect (2*k) (4*k+1),
      128≤header a.tab → HasMarked a d) : EpsilonUniform d ε := by
  obtain ⟨k,hk,eps⟩ := WordRAM.WordTime.chooseTuning ε h
  obtain ⟨a,hdr⟩ := PortEpochBandOfficial.recipe k hk
  exact ((supply k hk a hdr).uniform hk).epsilon hk eps

#print axioms HasMarked.uniform
#print axioms epsilon_from_marked
end WordAudit.Clock.Agenda.Send.High.Grid
