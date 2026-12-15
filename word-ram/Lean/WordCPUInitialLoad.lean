import WordCPUColdProtected
import WordCPUColdJoinShape
import WordGaugePulseCost
import WordClockRestartHop

namespace WordRAM.FieldCPU.Cold
open Lean.Grind WordRAM Ordinary Native ParityCode
open WordRelative.Source (Good boot seed Full)
open WordRAM.FieldCPU.Joined (Exits)
open WordRAM.FieldCPU.ContactSeed.Invoice (coldBill coldLarge coldSmall)
open WordBootComputedBudget (seedBound seedReady launchRoom)
open WordBootComputedArm (compatibleBits protectedBoot)
open PortController (grand)
open PortBill (physical)
open RollKernel (Recipe)
open StencilStartup (directory)
open RollCode (pack)
open WordAudit.Clock.Agenda.Send (Arrival)
open WordBootAuxCPU (jumpAt)
set_option maxHeartbeats 2700000
set_option maxRecDepth 15000
set_option linter.unusedSectionVars false

/-- Full-width cold loading, then the literal branch to the search entry. -/
theorem coldLargeAt {k : Nat} (a:Recipe .rect (2*k) (4*k+1)) (ex:Exits)
    (resume stop ret d m g padding : Nat) (tail : List Code)
    {F : Type} [Lean.Grind.Field F] [DecidableEq F] [Fintype F]
    (A : Nat→Nat→F) (w : Nat→Int)
    (legal : (integerInput m g A w).Legal) (even : m%2=0) (large : 4≤m)
    (bounded : ∀i<g,(w i).natAbs≤(2*g+2)^d)
    (resumeLength : (WordBootComputed.program a ex resume stop []).length=resume)
    (coldWords : Nat) :
    let u:=integerInput m g A w
    let W:=(u.n+2)^d
    let back:=setupCode a.tab resume++(.ordinary (.jump ret))::tail
    let prog:=WordBootComputed.program a ex resume stop back
    let b:=compatibleBits a ex resume stop back d u.n padding
    let C:=finiteCodec F
    let I:=rom b C u w
    let _n:=seedBound a ex resume stop back u
    let lim:=launchRoom a ex resume stop back u
    ret≤prog.length → Small b lim → Small coldWords 5000 → WordGlobalWidth.bits coldWords d u.n≤b →
    ∀ok:Good a.tab rational u (boot a.tab rational u),
      ∃s p j,Run C I prog (cold C I) (.step s) p ∧
        p≤coldBill a.tab u ∧ j≤46*grand u+2 ∧
        WordAudit.Clock.Agenda.Send.High.Arrival C prog a.tab rational u ret (WordRenewRoom.cap u W) (seed ok).x s j lim
          (directory a.tab u.n+physical u.n*physical u.n) := by
  intro u W back prog b C I n lim retPC ws mem add ok
  obtain ⟨ready,top,res,static,length,high,const⟩:=seedReady a ex resume stop back u
  have room : Small b n := ws.down (Nat.le_add_right n _)
  have six : Small b 66 := room.down (by change 100000≤n at const;omega)
  have ww : ∀i<g,(w i).natAbs≤(2*g+2)^d := bounded
  obtain ⟨ok₀,J,x,H,X,j,run,cost,first,cash,dir,table,blank,start,buf,ordinary,sealKeep,high0,high1,model⟩:=
    protectedBoot a ex resume stop back d m g padding A w legal even large ww n
      ready top res static room (six.down (by decide))
  have okEq : ok₀=ok:=Subsingleton.elim _ _
  subst ok₀
  let front₀ := WordBootComputed.program a ex resume stop []
  let endBody := doneAt a.tab resume
  let more : List Code := [.ordinary (.jump ret)]++tail
  have front₀Len : front₀.length=resume:=resumeLength
  obtain ⟨whole,nProg,atJump⟩:=joinShape a ex resume stop ret tail resumeLength
  have whole' : prog=front₀++setupCode a.tab front₀.length++more:=whole
  have nEnd : endBody+1≤n := nProg.trans length
  have endFit : doneAt a.tab front₀.length≤n := by
    rw [front₀Len]
    exact (Nat.le_succ _).trans nEnd
  have codeFit : (front₀++setupCode a.tab front₀.length++more).length≤n := by
    rw [←whole']
    exact length
  have st : Start (front₀++setupCode a.tab front₀.length++more) u (pack x X front₀.length) n := by
    rw [←whole',front₀Len]
    exact start
  have en : Enabled a.tab rational u (seed ok).x :=
    ⟨large,even,legal,ok,WordRelative.Source.Reach.start ok⟩
  obtain ⟨t,q,m₁,body,pay,cap₁,goal⟩:=
    initialBody (C:=C) (I:=I) (d:=d) (cold:=coldWords) front₀ more en first cash dir table st ordinary buf model
      sealKeep high1 blank endFit codeFit
      ws six (integerWeights m g A w) bounded (Nat.le_refl _) mem add
  rw [←whole',front₀Len] at body goal
  obtain ⟨s,step,ready⟩:=goal.hop I atJump (ws.down ((Nat.le_succ _).trans (nEnd.trans (Nat.le_add_right _ _)))) retPC
  refine ⟨s,j+(q+1),m₁,run.append (body.append step),?_,cap₁,ready⟩
  change j≤15100000*(u.m*u.n*u.n*WordAudit.blockWidth (grand u)) at cost
  exact (Nat.add_le_add cost (Nat.add_le_add_right pay 1)).trans
    (by simpa only [setupFee] using coldLarge en)

#print axioms coldLargeAt
end WordRAM.FieldCPU.Cold
