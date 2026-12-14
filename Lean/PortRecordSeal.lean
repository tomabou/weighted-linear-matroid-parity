import PortRecordHop

/-! Four immutable handle words terminate each 6*N block, in descending
order: the root pointer, sorted endpoint base, cardinality, and address
of the builder's final pointer. Register 97 becomes the next free floor. -/
namespace PortRecordPlace
open Lean.Grind ParityCode ParityMachine PortChart ParityRectRun

def fieldOps (src : Nat) : List Atom := [.dec 87,.save 87 src]
def load : List Atom := [.get 88 60,.mov 97 87]
def sealOps := load ++ fieldOps 88 ++ fieldOps 89 ++ fieldOps 90 ++ fieldOps 60

structure Pushed (x z : Ctrl F P) (src : Nat) : Prop where
  next : z.index 87=x.index 87-1
  word : z.index (x.index 87-1)=x.index src
  keep : ∀ i, i≠87 → i≠x.index 87-1 → z.index i=x.index i

structure Signed (x z : Ctrl F P) : Prop where
  top : z.index 97=x.index 87
  root : z.index (x.index 87-1)=x.index (x.index 60)
  labels : z.index (x.index 87-2)=x.index 89
  length : z.index (x.index 87-3)=x.index 90
  cell : z.index (x.index 87-4)=x.index 60
  keep : ∀ i, i<60 ∨ 100≤i ∧ i<x.index 87-4 → z.index i=x.index i
  val : z.value=x.value
  field : z.field=x.field
  res : z.result=x.result

variable {F P : Type} {x y : Ctrl F P} {src : Nat}
  [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P}

omit [DecidableEq F] [DecidableLE P] in
theorem fieldOp (src : Nat) (h : src≠87) (lo : 100<x.index 87) :
    Pushed x (after sc x (fieldOps src)) src := by
  have free : 87≠x.index 87-1 := by omega
  refine ⟨?_,?_,?_⟩
  · simp [fieldOps,after,act,setI,put,h,free]
  · simp [fieldOps,after,act,setI,put,h]
  intro i h₁ h₂
  simp [fieldOps,after,act,setI,put,h,h₁,h₂]

omit [DecidableEq F] [DecidableLE P] in
theorem commit (sc : Scalars P) (x : Ctrl F P) (lo : 104≤x.index 87) :
    Signed x (after sc x sealOps) := by
  let a := after sc x load
  let b := after sc a (fieldOps 88)
  let c := after sc b (fieldOps 89)
  let d := after sc c (fieldOps 90)
  let z := after sc d (fieldOps 60)
  have pa : a.index 87=x.index 87 := rfl
  have hold (i : Nat) (p : i≠88) (q : i≠97) : a.index i=x.index i := by
    simp [a,load,after,act,setI,put,p,q]
  have one : Pushed a b 88 := fieldOp _ (by decide) (by omega)
  have pb := one.next
  have two : Pushed b c 89 := fieldOp _ (by decide) (by omega)
  have pc := two.next
  have three : Pushed c d 90 := fieldOp _ (by decide) (by omega)
  have pd := three.next
  have four : Pushed d z 60 := fieldOp _ (by decide) (by omega)
  change Signed x z
  refine ⟨?_,?_,?_,?_,?_,?_,rfl,rfl,rfl⟩
  · rw [four.keep _ (by decide) (by omega),three.keep _ (by decide) (by omega),
      two.keep _ (by decide) (by omega),one.keep _ (by decide) (by omega)]
    rfl
  · rw [four.keep _ (by omega) (by omega),three.keep _ (by omega) (by omega),
      two.keep _ (by omega) (by omega),←pa,one.word]
    rfl
  · rw [four.keep _ (by omega) (by omega),three.keep _ (by omega) (by omega),
      show x.index 87-2=b.index 87-1 by omega,two.word,one.keep _ (by decide) (by omega)]
    rfl
  · rw [four.keep _ (by omega) (by omega),show x.index 87-3=c.index 87-1 by omega,
      three.word,two.keep _ (by decide) (by omega),one.keep _ (by decide) (by omega)]
    rfl
  · rw [show x.index 87-4=d.index 87-1 by omega,four.word,
      three.keep _ (by decide) (by omega),two.keep _ (by decide) (by omega),
      one.keep _ (by decide) (by omega)]
    rfl
  · intro i free
    rw [four.keep _ (by omega) (by omega),three.keep _ (by omega) (by omega),
      two.keep _ (by omega) (by omega),one.keep _ (by omega) (by omega),
      hold _ (by omega) (by omega)]

#print axioms fieldOp
#print axioms commit

end PortRecordPlace
