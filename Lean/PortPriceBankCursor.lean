import PortPriceBankLaunch

/-! Two simultaneous linear walks keep the original paired prices and
new endpoint bank aligned. All pointer increments below are actual
index operations. -/
namespace PortChart.PriceBank
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false
open Lean.Grind PortChart PortController PortPivot PortEvent ParityCode ParityMachine
open ParityPrice (Lex)
open ParityPriceDigits (count)

def addressedStep : List Nat := [51,52,52,53,53,54,55,56,57,54,55,56,57,
  54,55,56,57,54,55,56,57,60,61]
def step : List Atom := addressedStep.map Atom.inc
def resetCursor : List Atom := [.lit 51 0]
def walkHead : List Atom := [.lit 51 0,.lit 52 16,.lit 53 17]
def walkSlots : List Atom := [.mov 54 46,.mov 55 46,.inc 55,.mov 56 55,.inc 56,.mov 57 56,.inc 57]
def walkTail : List Atom := [.mov 60 40,.mov 61 40,.lit 64 2]
def walkCmd := block walkHead ;;ₚ block walkSlots ;;ₚ block walkTail
def beginWalk := walkCmd ;;ₚ incBy 61 4

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {x : Ctrl F P} (D : Job F P)

structure Cursor (x : Ctrl F P) (j old : Nat) : Prop where
  iteration : x.index 51=j
  source0 : x.index 52=slot (old+j)
  source1 : x.index 53=slot (old+j)+1
  target : Slots x (D.bank+4*(old+j))
  g : x.index 60=D.coef+old+j
  kind : x.index 61=D.coef+count D.u+old+j
  two : x.index 64=2

structure Fixed (x y : Ctrl F P) : Prop where
  i : ∀ a, a<51 ∨ 100≤a → y.index a=x.index a
  f : y.field=x.field
  v : y.value=x.value
  r : y.result=x.result

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem Fixed.trans {a b c : Ctrl F P} (h : Fixed a b) (k : Fixed b c) : Fixed a c :=
  ⟨fun i hi => (k.i i hi).trans (h.i i hi),k.f.trans h.f,k.v.trans h.v,k.r.trans h.r⟩

omit [DecidableEq F] [DecidableLE P] in
theorem bump (sc : Scalars P) (x : Ctrl F P) (rs : List Nat) (i : Nat) :
    (after sc x (rs.map Atom.inc)).index i=x.index i+rs.count i := by
  induction rs generalizing x with
  | nil => simp [after]
  | cons a rs ih =>
    simp only [List.map_cons,after,ih,act,setI,put,List.count_cons]
    by_cases h : i=a
    · subst a; simp;omega
    · simp [h,Ne.symm h]

omit [DecidableEq F] [DecidableLE P] in
theorem bumpStable (sc : Scalars P) (x : Ctrl F P) (rs : List Nat) :
    let y := after sc x (rs.map Atom.inc)
    y.field=x.field ∧ y.value=x.value ∧ y.result=x.result := by
  induction rs generalizing x with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons a rs ih => exact ih (act sc x (.inc a))

theorem stepExact {j old : Nat} (p : Cursor D x j old) :
    Cursor D (after D.sc x step) (j+1) old ∧ Fixed x (after D.sc x step) := by
  have a := p.target.a0
  have b := p.target.a1
  have c := p.target.b0
  have d := p.target.b1
  have k := bumpStable D.sc x addressedStep
  refine ⟨⟨?_,?_,?_,⟨?_,?_,?_,?_⟩,?_,?_,?_⟩,⟨?_,k.1,k.2.1,k.2.2⟩⟩
  all_goals try intro i hi
  all_goals
    simp only [step,bump,p.iteration,p.source0,p.source1,p.g,p.kind,p.two,a,b,c,d,slot]
  all_goals
    first | (simp [addressedStep] <;> omega) | (rw [show addressedStep.count i=0 by
      simp [addressedStep,List.count_cons,show 51≠i by omega,show 52≠i by omega,
        show 53≠i by omega,show 54≠i by omega,show 55≠i by omega,show 56≠i by omega,
        show 57≠i by omega,show 60≠i by omega,show 61≠i by omega]];omega)

theorem stepRun {j old : Nat} (p : Cursor D x j old) :
    ∃ y, Runs D.sc D.u (block step) x y 23 ∧ Cursor D y (j+1) old ∧ Fixed x y :=
  ⟨_,straight D.sc D.u x step,stepExact D p⟩

#print axioms stepRun
end PortChart.PriceBank
