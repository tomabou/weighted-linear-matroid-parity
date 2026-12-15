import PortPriceBankCore

/-! One pair of value cells is published. Low scratch values and the
source pair are not modified. A single branch negates both coordinates
or copies both exactly. -/
namespace PortChart.PriceBank
open Lean.Grind PortChart ParityCode ParityMachine
open ParityPrice (Lex)

def output (a b : Nat) (src : Nat) (neg : Bool) : List Atom :=
  if neg then [.subW (.ptr a) (.reg 4) (.reg src),
    .subW (.ptr b) (.reg 4) (.reg (src+1))]
  else [.addW (.ptr a) (.reg src) (.reg 4),
    .addW (.ptr b) (.reg (src+1)) (.reg 4)]

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {x : Ctrl F P}

structure WrittenAt (x y : Ctrl F P) (a b : Nat) (v : Lex P) : Prop where
  index : y.index=x.index
  field : y.field=x.field
  res : y.result=x.result
  main : y.value a=v.main
  aux : y.value b=v.aux
  keep : ∀ i, i≠a → i≠b → y.value i=x.value i

omit [DecidableEq F] [DecidableLE P] in
theorem writes (a b c : Nat) (neg : Bool) (zero : x.value 4=0)
    (lo : 16≤x.index a) (_hi : 16≤x.index b) (sep : x.index a≠x.index b) (small : c+1<16) :
    WrittenAt x (after sc x (output a b c neg)) (x.index a) (x.index b)
      (let v := read x (regs c); if neg then -v else v) := by
  have ab := Ne.symm sep
  have no4 : 4≠x.index a := by omega
  have noc : c+1≠x.index a := by omega
  cases neg <;> refine ⟨rfl,rfl,rfl,?_,?_,?_⟩
  all_goals try intro i ia ib
  all_goals simp only [output,after,act,setV,put,Adr.atReg,read,regs,ite_true,ite_false,
    Bool.false_eq_true,ab,sep,no4,noc,zero]
  all_goals try rw [ite_eq_right ia,ite_eq_right ib]
  all_goals try rw [ite_eq_right ib,ite_eq_right ia]
  all_goals try rfl
  all_goals try change (0:P) - _ = -_
  all_goals grind

theorem execute (a b c : Nat) (neg : Bool) (zero : x.value 4=0)
    (lo : 16≤x.index a) (hi : 16≤x.index b) (sep : x.index a≠x.index b) (small : c+1<16) :
    ∃ y, Runs sc u (block (output a b c neg)) x y 2 ∧
      WrittenAt x y (x.index a) (x.index b) (let v := read x (regs c); if neg then -v else v) := by
  refine ⟨_,(straight sc u x _).mono ?_,writes a b c neg zero lo hi sep small⟩
  cases neg <;> simp [output]

#print axioms execute
end PortChart.PriceBank
