import WordCPUUniform
import WordGrowQuietInstall

namespace WordAudit.Clock.Agenda.Send.High.Grid
open Lean.Grind WordRAM Ordinary Native ParityCode
open RollKernel (Recipe)
open WordAudit.Sweep
set_option linter.unusedSectionVars false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

/-- A concrete initial relocation template. The executable targets for the
verified cold, loop, contact and return paths are inserted by the compiler;
zero here is not an externally provided target for any paid transition. -/
def wordDesign (d:Nat) : Design :=
  let ex : FieldCPU.Joined.Exits := ⟨0,0,0,0,0,fun _=>0⟩
  ⟨d,ex,0,0,0,0,0,[],[],[],ex,ex,0,0,[],[],[]⟩

variable {k:Nat} (a:Recipe .rect (2*k) (4*k+1)) (g:Design)
  (marked:Nat→Nat→List Code) (A₀:Nat)

def markedWidth := bitWidth a g (Seed.sectionAt a.tab) (Bind.mountedAt a.tab) (quietPost marked) A₀

/-- The actual dynamic marked-arm receipt is the only open obligation at
this boundary; all other instruction intervals are installed by the compiler. -/
theorem piecesOfMarked (shape:∀p pc,(marked p pc).length=(marked p 0).length)
    (handler : ∀ (F:Type) [Lean.Grind.Field F] [DecidableEq F] [Fintype F] (m cols:Nat)
      (M:Nat→Nat→F) (w:Nat→Int),
      (∀i<cols,(w i).natAbs≤(2*cols+2)^g.d) →
      let p:=stationed a (loadedSeed a g) marked
      let u:=integerInput m cols M w
      let b:=markedWidth a g marked A₀ u.n
      let C:=finiteCodec F
      let I:=rom b C u w
      let W:=(u.n+2)^g.d
      u.Legal → m%2=0 → 4≤m →
      Marked a C I.weights (binary a p) rational u (loopHead a p) (WordRenewRoom.cap u W) A₀ marked) :
    NativePieces a g.d := by
  let sweep:=Seed.sectionAt a.tab
  let sched:=Bind.mountedAt a.tab
  let post:=quietPost marked
  let g₁:=loadedSeed a g
  let pad:=wordPad a g sweep sched post A₀
  refine ⟨g,sweep,sched,post,A₀,rfl,fixedBranch a g₁ shape,?_⟩
  intro F f eq finite m cols M w bounds p u b C I W D legal even big
  have ints : WordSize.Axis.Integers rational u W := fun i hi =>
    ⟨w i,integerWeights m cols M w i hi,bounds i hi⟩
  have down (z:Nat) (l:z≤pad) : Small pad z :=
    Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) l)
  have base : Small pad 5000 := down 5000 ((Nat.le_succ 5000).trans (le_max_left _ _))
  have lift : WordGlobalWidth.bits pad g.d u.n≤b :=
    roomLift a g sweep sched post A₀ u.n
  exact Marked.quiet (g:=g₁) shape rfl rfl legal even big ints (Nat.le_refl _) base lift
    (handler F m cols M w bounds legal even big)

#print axioms piecesOfMarked
end WordAudit.Clock.Agenda.Send.High.Grid
