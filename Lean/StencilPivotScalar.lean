import StencilShearScalar
import FivePivot
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
The scalar instructions of a dictionary pivot. First write a uniform
signed stream to fresh memory. Then correct its single special position
by appending one (left) or the reciprocal pivot (right).
-/
namespace StencilPivotScalar
open Lean.Grind StencilCode ParityMachine
open RollCode (Tape setF)
variable {F : Type} [Field F] [DecidableEq F] {x y : Tape F}

def raw (right : Bool) (v inv : F) := if right then v * inv else -v
def extra (right : Bool) (inv : F) : F := if right then inv else 1

def write (right : Bool) : Cmd :=
  if right then .atom (.set 10 1) ;;ₜ .part (.atom (.prod 25 10 2))
  else .part (.gates 0 [.minus 0 0,.minus 0 1]) ;;ₜ .part (.atom (.store 25 1))

def patch (right : Bool) : Cmd :=
  if right then .part (.atom .zero) ;;ₜ .atom (.add 2) ;;ₜ .atom (.store 26 26)
  else .part (.gates 0 [.one]) ;;ₜ .atom (.store 26 26)

structure Written (x y : Tape F) (addr : Nat) (v : F) : Prop where
  fixed : ∀ k, k≠10 → y.ix k=x.ix k
  far : ∀ k, 3≤k → k≠addr → y.mem k=x.mem k
  value : y.mem addr=v

theorem store (right : Bool) (x : Tape F) :
    ∃ y, Runs (write right) x y 3 ∧
      Written x y (x.ix 25) (raw right (x.mem 1) (x.mem (x.ix 2))) := by
  cases right with
  | false =>
    let z := setF (setF x 0 (x.mem 0-x.mem 0)) 1 (x.mem 0-x.mem 0-x.mem 1)
    have g : RollCode.Eval (.gates 0 [.minus 0 0,.minus 0 1]) x z 2 := by
      apply RollCode.Eval.gates (f:=z.mem)
      simp [z,setF,TensorTape.run,TensorTape.eval,put]
    refine ⟨_,⟨_,.seq (.part g) (.part (.atom _ (.store 25 1))),Nat.le_refl _⟩,
      fun _ _ => rfl,?_,?_⟩
    · intro k h e
      simp [RollCode.act,z,setF,put,e,show k≠1 by omega,show k≠0 by omega]
    simp only [RollCode.act,z,setF,put,raw,Bool.false_eq_true,Nat.reduceEqDiff,if_true,if_false]
    grind
  | true =>
    refine ⟨_,⟨_,.seq (.atom _ (.set 10 1)) (.part (.atom _ (.prod 25 10 2))),by decide⟩,
      ?_,?_,?_⟩
    · intro k h
      simp [act,RollCode.act,RollCode.setI,setF,put,h]
    · intro k _ e
      simp [act,RollCode.act,RollCode.setI,setF,put,e]
    simp [act,RollCode.act,RollCode.setI,setF,put,raw]

theorem adjust (right : Bool) (x : Tape F) (lo : 3≤x.ix 26) (start : 3≤x.ix 2) :
    ∃ y, Runs (patch right) x y 3 ∧
      Written x y (x.ix 26) (extra right (x.mem (x.ix 2))+x.mem (x.ix 26)) := by
  cases right with
  | false =>
    let z := setF x 0 1
    have g : RollCode.Eval (.gates 0 [.one]) x z 1 := by
      apply RollCode.Eval.gates (f:=z.mem)
      rfl
    refine ⟨_,⟨_,.seq (.part g) (.atom _ (.store 26 26)),by decide⟩,
      fun _ _ => rfl,?_,?_⟩
    · intro k h e
      simp [act,z,setF,put,e,show k≠0 by omega]
    simp [act,z,setF,put,extra,show x.ix 26≠0 by omega]
  | true =>
    refine ⟨_,⟨_,.seq (.part (.atom _ .zero)) (.seq (.atom _ (.add 2))
      (.atom _ (.store 26 26))),Nat.le_refl _⟩,fun _ _ => rfl,?_,?_⟩
    · intro k h e
      simp [act,RollCode.act,setF,put,e,show k≠0 by omega]
    have h : x.ix 2≠0 := by omega
    simp only [act,RollCode.act,setF,put,extra,if_true,if_neg h,if_neg (show x.ix 26≠0 by omega)]
    grind

#print axioms store
#print axioms adjust
end StencilPivotScalar
