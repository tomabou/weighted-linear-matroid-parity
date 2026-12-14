import PortIndexBounds

/-! Score the actual record pair read from a cursor head. Two positive
endpoints advance twice as fast as a positive/idle pair, so the common
clock denominator gives either the sum or twice the sum. -/
namespace PortIndexDue
open Lean.Grind PortChart ParityCode ParityMachine
open ParityPrice (Lex)
set_option maxHeartbeats 1100000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

def setup : List Atom := [.mov 52 50,.inc 52,.mov 53 51,.inc 53]
def sum : List Atom :=
  [.addW (.reg 8) (.ptr 50) (.ptr 51),.addW (.reg 9) (.ptr 52) (.ptr 53)]
def twice : List Atom := [.addW (.reg 8) (.reg 8) (.reg 8),.addW (.reg 9) (.reg 9) (.reg 9)]
def program (direct : Bool) : Cmd := block setup ;;ₚ block sum ;;ₚ block (if direct then [] else twice)

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {x : Ctrl F P}

def pair (x : Ctrl F P) (i : Nat) : Lex P :=
  ⟨x.value (x.index i),x.value (x.index i+1)⟩

def due (x : Ctrl F P) (direct : Bool) : Lex P :=
  let w := pair x 50+pair x 51
  if direct then w else w+w

theorem run (direct : Bool) (L : 100≤x.index 50) (R : 100≤x.index 51) :
    ∃ y, Runs sc u (program direct) x y 8 ∧
      PortIndexThreshold.limit y=due x direct ∧
      (∀ i, i≠52 → i≠53 → y.index i=x.index i) ∧
      (∀ i, i≠8 → i≠9 → y.value i=x.value i) ∧
      y.field=x.field ∧ y.result=x.result := by
  let a := after sc x setup
  let b := after sc a sum
  let k := if direct then [] else twice
  let y := after sc b k
  have l : a.index 50=x.index 50 := by simp [a,setup,after,act,setI,put]
  have r : a.index 51=x.index 51 := by simp [a,setup,after,act,setI,put]
  have lp : a.index 52=x.index 50+1 := by simp [a,setup,after,act,setI,put]
  have rp : a.index 53=x.index 51+1 := by simp [a,setup,after,act,setI,put]
  have nop : x.index 50+1≠8 := by omega
  have noq : x.index 51+1≠8 := by omega
  have vals (i : Nat) : a.value i=x.value i := rfl
  have vi₁ : b.value 8=x.value (x.index 50)+x.value (x.index 51) := by
    simp [b,sum,after,act,setV,put,Adr.atReg,l,r,vals]
  have vi₂ : b.value 9=x.value (x.index 50+1)+x.value (x.index 51+1) := by
    simp [b,sum,after,act,setV,put,Adr.atReg,lp,rp,nop,noq,vals]
  have sumFrame (i : Nat) (a₁ : i≠8) (a₂ : i≠9) : b.value i=x.value i := by
    simp [b,sum,after,act,setV,put,Adr.atReg,a₁,a₂,vals]
  refine ⟨y,((straight _ _ _ _).seq ((straight _ _ _ _).seq (straight _ _ _ _))).mono
    (by cases direct <;> decide),?_,?_,?_,?_,?_⟩
  · cases direct <;> apply ParityPrice.ext <;>
      simp [PortIndexThreshold.limit,y,k,twice,after,act,setV,put,Adr.atReg,due,pair,vi₁,vi₂] <;> rfl
  · intro i hi hj
    cases direct <;> simp [y,k,twice,b,sum,a,setup,after,act,setV,setI,put,hi,hj]
  · intro i hi hj
    cases direct <;> simp [y,k,twice,after,act,setV,put,Adr.atReg,hi,hj,sumFrame i hi hj]
  · cases direct <;> rfl
  · cases direct <;> rfl

#print axioms run
end PortIndexDue
