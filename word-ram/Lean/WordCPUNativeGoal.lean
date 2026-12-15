import WordCPUPrepared
import WordGaugePulseComplete

namespace WordAudit.Clock.Agenda.Send.High.Grid
open Lean.Grind WordRAM Ordinary Native ParityCode
open WordRelative.Source (Full)
open RollKernel (Recipe)
open FieldCPU (env)
open PortBill (physical)
open StencilStartup (directory)
open WordBootComputedArm (fullFactor)
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false

variable {k : Nat} (a:Recipe .rect (2*k) (4*k+1)) (g:Design)
  (sweep schedule:Nat→List Code) (post:Nat→Nat→List Code)

/-- Terminal dispatch for a selected fixed image. The constructor for the
quiet/clock receipt must still be supplied by its actual machine proof. -/
theorem configured
    (fixed : fixedPost a (loadedSeed a g) sweep schedule post)
    (A0 m g0 : Nat) {F : Type} [Lean.Grind.Field F] [DecidableEq F] [Fintype F]
    (M : Nat→Nat→F) (w : Nat→Int) (kpos:0<k)
    (full : Full (integerInput m g0 M w))
    (bounded : ∀i<g0,(w i).natAbs≤(2*g0+2)^g.d) :
    let p:=compiled a g sweep schedule post
    let u:=integerInput m g0 M w
    let b:=bitWidth a g sweep schedule post A0 u.n
    let C:=finiteCodec F
    let I:=rom b C u w
    let W:=(u.n+2)^g.d
    let D:=directory a.tab u.n+physical u.n*physical u.n
    (u.Legal → m%2=0 → 4≤m →
      QuietOnly a C I.weights (binary a p) rational u (loopHead a p) (WordRenewRoom.cap u W)
        (High.premium a u.n A0) D (High.reserveAt a u) (High.serviceAt a u) (High.bankAt a u)) →
      ∃o p₀,Run C I (binary a p) (cold C I) (.finish o) p₀ ∧
        u.right (reveal o) ∧ p₀^(2*k)≤(fullFactor a g.d A0*max 1 m)^(2*k)*(max 1 u.n)^(5*k+1) := by
  intro p u b C I W D quiet
  have code : binary a p = WordBootComputed.program a g.ex (coldPC a g) g.halt
      (coldTail a g sweep schedule post) := cold_end a g sweep schedule post fixed
  rw [code]
  apply WordBootComputedArm.complete a g.ex (coldPC a g) g.halt (coldTail a g sweep schedule post)
    g.d A0 (wordPad a g sweep schedule post A0) m g0 M w kpos full bounded
  intro legal even big
  have loaded := largeProgram a g sweep schedule post fixed A0 m g0 M w kpos big even legal bounded (quiet legal even big)
  rw [code] at loaded
  exact loaded

theorem configured_words (A n : Nat) :
    let C₀:=WordBootComputedArm.pairedCoefficient a g.ex (coldPC a g) g.halt
      (coldTail a g sweep schedule post) g.d (wordPad a g sweep schedule post A)
    let b:=bitWidth a g sweep schedule post A n
    WordRAM.logUnit n≤b ∧ b≤C₀*WordRAM.logUnit n :=
  WordBootComputedArm.pairedWidth a g.ex (coldPC a g) g.halt (coldTail a g sweep schedule post)
    g.d (wordPad a g sweep schedule post A) n

#print axioms configured
#print axioms configured_words
end WordAudit.Clock.Agenda.Send.High.Grid
