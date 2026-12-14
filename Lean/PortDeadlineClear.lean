import PortDeadlineModel
/-! The blank winner bank is actually cleared using a fixed linear-range
walk. Only index words in the reservation and the mutable cursor change. -/
namespace PortDeadlineClear
open Lean.Grind PortChart ParityCode ParityMachine
set_option maxHeartbeats 700000
set_option linter.unusedSimpArgs false

def body : List Atom := [.save 86 84,.inc 86]
def program : Cmd := PortChart.loop (.le 87 86) (block body)

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {x : Ctrl F P}

structure Cleared (x y : Ctrl F P) : Prop where
  cursor : y.index 86=x.index 87
  protect : ∀ i, i≠86 → y.index i=if x.index 86≤i ∧ i<x.index 87 then 0 else x.index i
  value : y.value=x.value
  field : y.field=x.field
  result : y.result=x.result

theorem run {n : Nat} (lo : 100≤x.index 86) (zero : x.index 84=0)
    (len : x.index 87=x.index 86+n) :
    ∃ y, Runs sc u program x y (4*n+1) ∧ Cleared x y := by
  induction n generalizing x with
  | zero =>
    have done : x.index 87=x.index 86 := by omega
    refine ⟨x,(Runs.stop sc u (d:=.le 87 86) (by simp [test,done]) _).mono (by decide),
      ⟨done.symm,?_,rfl,rfl,rfl⟩⟩
    intro i ne
    have impossible : ¬(x.index 86≤i ∧ i<x.index 87) := by omega
    simp [impossible]
  | succ n ih =>
    let a := after sc x body
    have go : ¬test x (.le 87 86) := by change ¬x.index 87≤x.index 86;omega
    have n₈₆ : (86:Nat)≠x.index 86 := by omega
    have move : a.index 86=x.index 86+1 := by simp [a,body,after,act,setI,put,n₈₆]
    have written (i : Nat) (ne : i≠86) : a.index i=if i=x.index 86 then 0 else x.index i := by
      simp [a,body,after,act,setI,put,ne,zero]
    have n₈₄ : (84:Nat)≠x.index 86 := by omega
    have n₈₇ : (87:Nat)≠x.index 86 := by omega
    have term : a.index 87=x.index 87 := by simp [written 87 (by decide),n₈₇]
    have zz : a.index 84=0 := by simp [written 84 (by decide),n₈₄,zero]
    obtain ⟨y,tail,out⟩ := ih (x:=a) (by rw [move];omega) zz (by rw [term,move,len];omega)
    refine ⟨y,(Runs.again go (straight sc u x body) tail).mono (by simp [body];omega),
      ⟨out.cursor.trans term,?_,out.value,out.field,out.result⟩⟩
    intro i ne
    rw [out.protect i ne,written i ne,move,term]
    by_cases now : i=x.index 86
    · subst i
      have a₀ : ¬(x.index 86+1≤x.index 86 ∧ x.index 86<x.index 87) := by omega
      have a₁ : x.index 86≤x.index 86 ∧ x.index 86<x.index 87 := by omega
      simp [a₀,a₁]
    · by_cases range : x.index 86≤i ∧ i<x.index 87
      · have r : x.index 86+1≤i ∧ i<x.index 87 := by omega
        simp [r,range]
      · have r : ¬(x.index 86+1≤i ∧ i<x.index 87) := by omega
        simp [r,range,now]

#print axioms run
end PortDeadlineClear
