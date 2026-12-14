import PortIndexUpperStrict
import PortIndexThreshold
import FiveScanFast
/-! Threshold arithmetic in the signed value tape. The lower cut uses
-h_x. The strict upper cut uses cap-h_x for two senders, or
half(cap)-h_x for a sender and an idle endpoint. -/
namespace PortIndexBounds
open Lean.Grind PortChart ParityCode ParityMachine
open ParityPrice (Lex)
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

def init : List Atom := [.mov 94 62,.inc 94]
def lower : List Atom :=
  [.subW (.reg 7) (.reg 8) (.reg 8),.subW (.reg 8) (.reg 7) (.ptr 62),
   .subW (.reg 9) (.reg 7) (.ptr 94)]
def upper (direct : Bool) : List Atom :=
  if direct then [.subW (.reg 8) (.reg 10) (.ptr 62),.subW (.reg 9) (.reg 11) (.ptr 94)]
  else [.half (.reg 12) (.reg 10),.half (.reg 13) (.reg 11),
    .subW (.reg 8) (.reg 12) (.ptr 62),.subW (.reg 9) (.reg 13) (.ptr 94)]

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] [OrderedAdd P] {sc : Scalars P} {u : Input F P} {x : Ctrl F P}

def cap (x : Ctrl F P) : Lex P := ⟨x.value 10,x.value 11⟩

theorem lowerMeaning (x y : Lex P) : (¬x+y≤0) ↔ ¬y≤ -x := by
  grind

theorem upperMeaning (sc : Scalars P) (cap x y : Lex P) (direct : Bool) :
    ¬ cap≤(if direct then x+y else (x+y)+(x+y)) ↔
      ¬ (if direct then cap else ParityPrice.half sc cap)-x≤y := by
  cases direct
  · have h := ParityPrice.halves sc cap
    simp only [Bool.false_eq_true,ite_false]
    grind
  · simp only [ite_true]
    grind

theorem lowerRun (ptr : 100≤x.index 62) :
    ∃ y, Runs sc u (block init ;;ₚ block lower) x y 5 ∧
      PortIndexThreshold.limit y= -PortIndexThreshold.key x ∧
      (∀ i, i≠94 → y.index i=x.index i) ∧
      (∀ i, i≠7 → i≠8 → i≠9 → y.value i=x.value i) ∧
      y.field=x.field ∧ y.result=x.result := by
  let a := after sc x init
  let y := after sc a lower
  have at₁ : a.index 62=x.index 62 := by simp [a,init,after,act,setI,put]
  have at₂ : a.index 94=x.index 62+1 := by simp [a,init,after,act,setI,put]
  have H (r : Nat) (lt : r<100) : x.index 62≠r := by omega
  have H' (r : Nat) (lt : r<100) : x.index 62+1≠r := by omega
  have ints (i : Nat) : a.value i=x.value i := rfl
  refine ⟨y,(straight _ _ _ _).seq (straight _ _ _ _),?_,?_,?_,rfl,rfl⟩
  · apply ParityPrice.ext
    · change y.value 8 = -x.value (x.index 62)
      simp [y,lower,after,act,setV,put,Adr.atReg,at₁,at₂,H 7 (by decide),
        H' 7 (by decide),H' 8 (by decide),ints] <;> grind
    · change y.value 9 = -x.value (x.index 62+1)
      simp [y,lower,after,act,setV,put,Adr.atReg,at₁,at₂,H 7 (by decide),
        H' 7 (by decide),H' 8 (by decide),ints] <;> grind
  · intro i h
    simp [y,lower,a,init,after,act,setV,setI,put,h]
  · intro i i7 i8 i9
    simp [y,lower,after,act,setV,put,Adr.atReg,i7,i8,i9,ints]

theorem upperRun (direct : Bool) (ptr : 100≤x.index 62) :
    ∃ y, Runs sc u (block init ;;ₚ block (upper direct)) x y 6 ∧
      PortIndexThreshold.limit y =
        (if direct then cap x else ParityPrice.half sc (cap x))-PortIndexThreshold.key x ∧
      (∀ i, i≠94 → y.index i=x.index i) ∧
      (∀ i, i≠8 → i≠9 → i≠12 → i≠13 → y.value i=x.value i) ∧
      y.field=x.field ∧ y.result=x.result := by
  let a := after sc x init
  let y := after sc a (upper direct)
  have at₁ : a.index 62=x.index 62 := by simp [a,init,after,act,setI,put]
  have at₂ : a.index 94=x.index 62+1 := by simp [a,init,after,act,setI,put]
  have H (r : Nat) (lt : r<100) : x.index 62≠r := by omega
  have H' (r : Nat) (lt : r<100) : x.index 62+1≠r := by omega
  have ints (i : Nat) : a.value i=x.value i := rfl
  refine ⟨y,((straight _ _ _ _).seq (straight _ _ _ _)).mono (by cases direct <;> decide),
    ?_,?_,?_,?_,?_⟩
  · apply ParityPrice.ext <;> cases direct <;>
      simp [PortIndexThreshold.limit,PortIndexThreshold.key,y,upper,after,act,setV,put,
        Adr.atReg,at₁,at₂,cap,ParityPrice.half,H 12 (by decide),H 13 (by decide),
        H' 12 (by decide),H' 13 (by decide),H' 8 (by decide),ints] <;> rfl
  · intro i h
    cases direct <;> simp [y,upper,a,init,after,act,setV,setI,put,h]
  · intro i i8 i9 i12 i13
    cases direct <;> simp [y,upper,after,act,setV,put,Adr.atReg,i8,i9,i12,i13,ints]
  · cases direct <;> rfl
  · cases direct <;> rfl

#print axioms lowerMeaning
#print axioms upperMeaning
#print axioms lowerRun
#print axioms upperRun
end PortIndexBounds
