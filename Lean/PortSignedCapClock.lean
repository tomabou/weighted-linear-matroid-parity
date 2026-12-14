import PortSignedCapResult

/-! Export a two-word arithmetic deadline and a separate presence bit.
A cut with zero remaining charge is never treated as absent. -/
namespace PortSignedCap
open Lean.Grind ParityPrice ParityCode ParityMachine
open PortChart hiding key choose
open PortChart.Exit (Books)
open ForestLine.Executable (Desk)
open PortDeadlineMerge (key cell)
open PortChart.PriceBank (regs ptrs)
set_option maxHeartbeats 3200000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] [OrderedAdd P] {sc : Scalars P} {u : Input F P} {x : Ctrl F P}

def capPull : List Atom := [.get 75 85,.mov 76 75,.inc 76,.lit 77 0]
def capDouble : List Atom := PortChart.PriceBank.add (regs 8) (ptrs 75 76) (ptrs 75 76)
def clock : Cmd := block capPull ;;ₚ fork (.le 75 77) (block [.lit 78 0])
  (block (capDouble++[.lit 78 1]))

def clockRead (x : Ctrl F P) : Option (Lex P) :=
  if x.index 78=0 then none else some (PortChart.PriceBank.read x (regs 8))

theorem clockRun (hi : x.index (x.index 85)≠0→100≤x.index (x.index 85)) :
    ∃ y,Runs sc u clock x y 9 ∧
      clockRead y=(cell x (x.index 85)).map (fun v=>v.1+v.1) ∧
      (∀ j,j<75 ∨ 78<j→y.index j=x.index j) ∧
      (∀ j,j≠8→j≠9→y.value j=x.value j) ∧
      y.field=x.field ∧ y.result=x.result := by
  let z := after sc x capPull
  have A : z.index 75=x.index (x.index 85) := by simp [z,capPull,after,act,setI,put]
  have B : z.index 76=x.index (x.index 85)+1 := by simp [z,capPull,after,act,setI,put]
  have C : z.index 77=0 := by simp [z,capPull,after,act,setI,put]
  have keep (j : Nat) (h : j<75 ∨ 78<j) : z.index j=x.index j := by
    have h75 : j≠75 := by omega
    have h76 : j≠76 := by omega
    have h77 : j≠77 := by omega
    simp [z,capPull,after,act,setI,put,h75,h76,h77]
  by_cases h : x.index (x.index 85)=0
  · let out := setI z 78 0
    have yes : test z (.le 75 77) := by simp [test,A,C,h]
    have t := (straight sc u x capPull).seq
      (Runs.yes yes (straight sc u z [.lit 78 0]) (block (capDouble++[.lit 78 1])))
    refine ⟨out,t.mono (by decide),?_,?_,fun _ _ _=>rfl,rfl,rfl⟩
    · simp [out,clockRead,setI,put,cell,h]
    · intro j fj
      have m : out.index j=z.index j := set_ne _ _ (by omega)
      exact m.trans (keep _ fj)
  have apart : x.index (x.index 85)+1≠8 := by have := hi h;omega
  let out := after sc z (capDouble++[.lit 78 1])
  have no : ¬test z (.le 75 77) := by simp [test,A,C,h]
  have t := (straight sc u x capPull).seq
    (Runs.no no (straight sc u z (capDouble++[.lit 78 1])) (block [.lit 78 0]))
  refine ⟨out,t.mono (by decide),?_,?_,?_,rfl,rfl⟩
  · simp [out,clockRead,capDouble,PortChart.PriceBank.add,PortChart.PriceBank.read,regs,ptrs,key,cell,h,after,act,
      setI,setV,put,Adr.atReg,A,B,apart,show z.value=x.value from rfl]
    rfl
  · intro j fj
    have h78 : j≠78 := by omega
    simp [out,capDouble,PortChart.PriceBank.add,after,act,setI,setV,put,h78,keep _ fj]
  · intro j j8 j9
    simp [out,capDouble,PortChart.PriceBank.add,regs,ptrs,Adr.atReg,after,act,
      setI,setV,put,j8,j9,show z.value=x.value from rfl]

#print axioms clockRun
end PortSignedCap
