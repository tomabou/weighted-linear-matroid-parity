import WordCPUNativeGoal
import PortEpochBandRecipe

/-!
The compiler-level statement uses a powered integer inequality to express
the asymptotic cost without conflating rational price arithmetic with RAM
instructions. The chosen binary, width function, and constants are outside
the field and instance quantifiers.
-/
namespace WordAudit.Clock.Agenda.Send.High.Grid
open Lean.Grind WordRAM Ordinary Native ParityCode
open WordRelative.Source (Full)
open RollKernel (Recipe)
open StencilPort (header)
open StencilStartup (directory)
open PortBill (physical)
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

/-- One fixed program and its word size, with one bound on actual instructions
for every supported field and input. -/
def Uniform (k d : Nat) :=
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
        t^(2*k)≤(Ctime*max 1 m)^(2*k)*(max 1 u.n)^(5*k+1)

/-- Static-piece provider: only the real recurrence handler is passed to
`configured`; no runtime choice of program, numerical parameters, or branch
targets is allowed. This proposition is not the end-to-end theorem. -/
def NativePieces {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (d : Nat) :=
  ∃ (g : Design) (sweep schedule : Nat→List Code) (post : Nat→Nat→List Code) (A₀ : Nat),
    g.d=d ∧ fixedPost a (loadedSeed a g) sweep schedule post ∧
    ∀ (F : Type) [Lean.Grind.Field F] [DecidableEq F] [Fintype F] (m cols : Nat)
      (M : Nat→Nat→F) (w : Nat→Int),
      (∀ i<cols,(w i).natAbs≤(2*cols+2)^g.d) →
      let p:=compiled a g sweep schedule post
      let u:=integerInput m cols M w
      let b:=bitWidth a g sweep schedule post A₀ u.n
      let C:=finiteCodec F
      let I:=rom b C u w
      let W:=(u.n+2)^g.d
      let D:=directory a.tab u.n+physical u.n*physical u.n
      u.Legal → m%2=0 → 4≤m →
      QuietOnly a C I.weights (binary a p) rational u (loopHead a p) (WordRenewRoom.cap u W)
        (High.premium a u.n A₀) D (High.reserveAt a u) (High.serviceAt a u) (High.bankAt a u)

theorem NativePieces.uniform {k d : Nat} {a : Recipe .rect (2*k) (4*k+1)}
    (hk : 0<k) (pieces : NativePieces a d) : Uniform k d := by
  obtain ⟨g,sweep,schedule,post,A₀,dg,fixed,quiet⟩:=pieces
  let back:=coldTail a g sweep schedule post
  let pad:=wordPad a g sweep schedule post A₀
  let β:=bitWidth a g sweep schedule post A₀
  let W:=WordBootComputedArm.pairedCoefficient a g.ex (coldPC a g) g.halt back g.d pad
  let Q:=WordBootComputedArm.fullFactor a g.d A₀
  refine ⟨binary a (compiled a g sweep schedule post),β,W,Q,configured_words a g sweep schedule post A₀,?_⟩
  intro F f eq finite m cols M w full bound
  have weights : ∀ i<cols,(w i).natAbs≤(2*cols+2)^g.d := by rw [dg]; exact bound
  exact configured a g sweep schedule post fixed A₀ m cols M w hk full weights
    (quiet F m cols M w weights)

theorem uniform_from_provider (k d : Nat) (hk : 0<k)
    (provide : ∀ a : Recipe .rect (2*k) (4*k+1), 128≤header a.tab → NativePieces a d) :
    Uniform k d := by
  obtain ⟨a,h⟩:=PortEpochBandOfficial.recipe k hk
  exact (provide a h).uniform hk

#print axioms NativePieces.uniform
#print axioms uniform_from_provider
end WordAudit.Clock.Agenda.Send.High.Grid
