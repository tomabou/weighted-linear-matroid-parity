import PortIndexLoad
import PortIndexPath

/-! Physical lower-level branches of the shared cursor's descent.
The continuation tape advances only for a left descent. Old immutable
descriptors are never edited. Right skips require no retained frame. -/
namespace PortIndexDescend
open Lean.Grind PortChart ParityCode ParityMachine
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

def left : List Atom := [.save 93 62,.inc 93,.save 93 63,.inc 93,.mov 91 61]
def right : List Atom := [.mov 91 63]
def hit : List Atom := [.mov 83 62,.mov 86 63,.lit 91 0]
def move : Cmd := fork (.le 92 65) (block left) (fork (.le 92 84) (block right) (block hit))
def step : Cmd := PortIndexLoad.classify ;;ₚ move
def loop : Cmd := PortChart.loop (.le 91 65) step

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {x y : Ctrl F P}

structure Pushed (x y : Ctrl F P) : Prop where
  cursor : y.index 91=x.index 61
  stack : y.index 93=x.index 93+2
  label : y.index (x.index 93)=x.index 62
  right : y.index (x.index 93+1)=x.index 63
  keep : ∀ i, i≠91 → i≠93 → i≠x.index 93 → i≠x.index 93+1 → y.index i=x.index i
  val : y.value=x.value
  field : y.field=x.field
  res : y.result=x.result

theorem pushed (p : 100≤x.index 93) : Pushed x (after sc x left) := by
  have ne (i : Nat) (l : i<100) : i≠x.index 93 := by omega
  have one (i : Nat) (l : i<100) : i≠x.index 93+1 := by omega
  have n (i : Nat) (l : i<100) : x.index 93≠i := by omega
  have h (i : Nat) (l : i<100) : x.index 93+1≠i := by omega
  have a : x.index 93≠x.index 93+1 := by omega
  have b : x.index 93+1≠x.index 93 := by omega
  refine ⟨?_,?_,?_,?_,?_,rfl,rfl,rfl⟩
  all_goals try intro i i1 i2 i3 i4
  all_goals simp [left,after,act,setI,put,ne 61 (by decide),ne 63 (by decide),ne 93 (by decide),
    one 61 (by decide),one 93 (by decide),n 91 (by decide),n 93 (by decide),
    h 91 (by decide),h 93 (by decide),a,b, *] <;> omega

theorem leftRun (zero : x.index 65=0) (mode : x.index 92=0) (p : 100≤x.index 93) :
    ∃ y, Runs sc u move x y 6 ∧ Pushed x y := by
  have yes : test x (.le 92 65) := by simp [test,mode,zero]
  exact ⟨_,Runs.yes yes (straight sc u x left) (fork (.le 92 84) (block right) (block hit)),pushed p⟩

theorem rightRun (zero : x.index 65=0) (one : x.index 84=1) (mode : x.index 92=1) :
    Runs sc u move x (setI x 91 (x.index 63)) 4 := by
  have no : ¬test x (.le 92 65) := by simp [test,mode,zero]
  have yes : test x (.le 92 84) := by simp [test,mode,one]
  exact Runs.no no (Runs.yes yes (straight sc u x right) (block hit)) (block left)

theorem hitRun (zero : x.index 65=0) (one : x.index 84=1) (mode : x.index 92=2) :
    let y := after sc x hit
    Runs sc u move x y 7 ∧ y.index 91=0 ∧ y.index 83=x.index 62 ∧ y.index 86=x.index 63 ∧
      (∀ i, i≠91 → i≠86 → i≠83 → y.index i=x.index i) ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result := by
  have no : ¬test x (.le 92 65) := by simp [test,mode,zero]
  have no' : ¬test x (.le 92 84) := by simp [test,mode,one]
  refine ⟨Runs.no no (Runs.no no' (straight sc u x hit) (block right)) (block left),
    ?_,?_,?_,?_,rfl,rfl,rfl⟩
  all_goals try intro i a b c
  all_goals simp [hit,after,act,setI,put, *]

#print axioms leftRun
#print axioms rightRun
#print axioms hitRun
end PortIndexDescend
