import WordGaugeBootDirectory
import WordLowSeedEntry
namespace WordRAM.Native.Pane.Boot
open Ordinary Probe ParityCode Lean.Grind ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span nonbasis)
open WordRelative.Source WordOrbit.Packed WordOrbit.Address
open RollCode (Tape)
open PortBill (physical)
open PortPivot PortEvent SinglePortStart
open ParityPriceDigits (count)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7400
variable {F P : Type} [Field F] [DecidableEq F]
  {u : Input F P} {x y : Sheet F P} {T : TensorBlocks.Table}
  {b D N n t i j z k p m l h c a q r : Nat} {d : Bid} {X Y Z : Tape F}
  {S : FiveStore.Store F}

open StencilCode
open RollCode (setI)
variable {xs ys : Entries} {v e o w : Nat}

open PortChart (fromResume fullStart Job)
open PortController (Written)
open Low32.Seed (writtenStart)
open WordRelative
variable [IntModule P] [LE P] [DecidableLE P] [DecidableEq P] [Std.IsLinearOrder P]
  [OrderedAdd P] [LT P] [Std.LawfulOrderLT P] {sc : Scalars P} {x₀ : Ctrl F P}

theorem actualHard (big : 4≤u.m) (even : u.m%2=0) (legal : u.Legal)
    (ok : Good T sc u (boot T sc u))
    (a : Written sc u x₀ (grand u)) (win : Winner u x₀ d) :
    ∃ (J : Job F P) (y : Ctrl F P), PortWeighted.Started T PortChart.PriceBank.program J y ∧
      J.u=u ∧ J.sc=sc ∧ J.d=d ∧ J.reserve=RollRoute.reserve T ∧ J.header=StencilPort.header T ∧ (seed ok).x=initialSheet T J.sc J.u (Source.clean J.u y) := by
  obtain ⟨pre,h,y,j,tr,rem,pc,fresh⟩ :=
    fullStart T PortChart.PriceBank.program 4 [] sc legal even big PortChart.PriceBank.uniform
  rw [List.append_nil] at tr
  have e : boot T sc u=y := atEnd tr (stopAt sc u pc) rem
  let J:=fromResume T h legal even
  have dd : d=J.d := Low32.Seed.Gate.Serial.unique a (writtenStart J) win J.start.first.optimal
  refine ⟨J,y,PortWeighted.started pc fresh,rfl,rfl,dd.symm,rfl,rfl,?_⟩
  change initialSheet T sc u (Source.clean u (boot T sc u))=_
  rw [e];rfl

theorem actual (big : 4≤u.m) (even : u.m%2=0) (legal : u.Legal)
    (ok : Good T sc u (boot T sc u))
    (a : Written sc u x₀ (grand u)) (win : Winner u x₀ d) :
    ∃ (J : Job F P) (y : Ctrl F P), PortWeighted.Started T PortChart.PriceBank.program J y ∧
      J.u=u ∧ J.sc=sc ∧ J.d=d ∧ (seed ok).x=initialSheet T J.sc J.u (Source.clean J.u y) := by
  obtain ⟨J,y,h,u,s,d,_,_,eq⟩:=actualHard big even legal ok a win
  exact ⟨J,y,h,u,s,d,eq⟩

theorem onSeed (big : 4≤u.m) (even : u.m%2=0) (legal : u.Legal)
    (ok : Good T sc u (boot T sc u))
    (a : Written sc u x₀ (grand u)) (win : Winner u x₀ d)
    (Q : Input F P→Scalars P→Bid→Sheet F P→Prop)
    (execute : ∀ (J : Job F P) (y : Ctrl F P), PortWeighted.Started T PortChart.PriceBank.program J y →
      Q J.u J.sc J.d (initialSheet T J.sc J.u (Source.clean J.u y))) :
    Q u sc d (seed ok).x := by
  obtain ⟨J,y,h,rfl,rfl,rfl,e⟩:=actual big even legal ok a win
  rw [e];exact execute J y h

#print axioms actualHard
#print axioms actual
#print axioms onSeed
end WordRAM.Native.Pane.Boot
