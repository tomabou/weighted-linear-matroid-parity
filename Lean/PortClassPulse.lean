import PortClass
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! A guarded append. The two class comparisons accept exactly the
active and selected codes for the requested side. The nonmatching
branch does not touch the destination word. -/
namespace PortClass
open Lean.Grind ParityMachine ParityCode ParityRectRun PortChart
open PortRoster (Roster Slot)
open PeelArray (Block)
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {F P : Type} {x y z : Ctrl F P} {u : Input F P}
    {M B Q T i j k A p q l d : Nat} {r : Roster} {g : Nat→Nat}
    {plus row : Bool} {L : List Nat}

def putOne := block [.save 14 15,.inc 14]
def pick := equal 19 16 (equal 20 17 putOne (equal 20 18 putOne skip)) skip

def Allow (x : Ctrl F P) :=
  x.index 19=x.index 16 ∧ (x.index 20=x.index 17 ∨ x.index 20=x.index 18)

structure Choice (x y : Ctrl F P) (i : Nat) (take : Bool) : Prop where
  fixed : ∀ j,j≠14 → (take=true → j≠x.index 14) → y.index j=x.index j
  target : y.index 14=x.index 14+take.toNat
  data : take=true → y.index (x.index 14)=i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Choice.no (x : Ctrl F P) (i : Nat) : Choice x x i false :=
  ⟨fun _ _ _=>rfl,rfl,fun h=>by contradiction,rfl,rfl,rfl⟩

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P}


theorem emitOne (sc : Scalars P) (u : Input F P) (lo : 103≤x.index 14) (atLabel : x.index 15=i) :
    ∃ y, Runs sc u putOne x y 2 ∧ Choice x y i true := by
  let y := after sc x [.save 14 15,.inc 14]
  refine ⟨y,straight sc u x _,?_,?_,?_,rfl,rfl,rfl⟩
  · intro j neq low
    simp [y,after,act,setI,put,neq,low rfl]
  · simp [y,after,act,setI,put,show 14≠x.index 14 by omega]
  intro _
  simp [y,after,act,setI,put,show x.index 14≠14 by omega,atLabel]

theorem decideRun (sc : Scalars P) (u : Input F P) (lo : 103≤x.index 14) (atLabel : x.index 15=i)
    {take : Bool} (ok : take=true ↔ Allow x) :
    ∃ y, Runs sc u pick x y 11 ∧ Choice x y i take := by
  by_cases role : x.index 19=x.index 16
  · by_cases first : x.index 20=x.index 17
    · rw [ok.mpr ⟨role,.inl first⟩]
      obtain ⟨y,m,h⟩ := emitOne sc u lo atLabel
      exact ⟨y,(Runs.eq role (Runs.eq first m _) skip).mono (by decide),h⟩
    by_cases second : x.index 20=x.index 18
    · rw [ok.mpr ⟨role,.inr second⟩]
      obtain ⟨y,m,h⟩ := emitOne sc u lo atLabel
      exact ⟨y,(Runs.eq role (Runs.ne first (Runs.eq second m skip) putOne) skip).mono (by decide),h⟩
    have off : take=false := Bool.eq_false_iff.mpr
      (fun h=>(ok.mp h).2.elim first second)
    rw [off]
    exact ⟨x,(Runs.eq role (Runs.ne first (Runs.ne second (Runs.skip sc u x) putOne)
      putOne) skip).mono (by decide),Choice.no _ _⟩
  have off : take=false := Bool.eq_false_iff.mpr (fun h=>role (ok.mp h).1)
  rw [off]
  exact ⟨x,(Runs.ne role (Runs.skip sc u x) _).mono (by decide),Choice.no _ _⟩

#print axioms decideRun
end PortClass
