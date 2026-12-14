import StencilClipPair
import ParityInsert
import FiveStoreBudget
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! A vacant row and a vacant column let the normal border be installed
by exactly one rank update. No assumption on the characteristic. The
equality below is valid even without invertibility; the physical guard
is needed separately in order to execute the reciprocal instruction. -/
namespace StencilClipSpec
open Lean.Grind StencilClipPair StencilClipPatch StencilClipGate
open ParityInsert
open ParityProjection (turn)
open FiveStore (Store eval dense Op)
variable {F : Type} [Field F] {A M : Nat→Nat→F} {H : Nat→Bool} {rev : Bool}
  {d r b t i j : Nat} {R C : List Nat}

def update (A : Nat→Nat→F) (H : Nat→Bool) (rev : Bool) (d r t b : Nat) : Op F :=
  .rank (left A H rev d r t) (right A H rev d r b)

def fresh (A : Nat→Nat→F) (t b : Nat) := (∀ j,A t j=0) ∧ (∀ i,A i b=0)

def enter (rev : Bool) (d r : Nat) := if rev then r else d
def gate (rev : Bool) (d r : Nat) := if rev then d else r

theorem one (zero : i=t ∨ j=b → A i j=0) :
    dense A (update A H rev d r t b) i j =
      create rev H H A (enter rev d r) (gate rev d r) t b i j := by
  cases rev <;>
    simp only [dense,update,left,right,sign,mask,StencilPivotScalar.raw,enter,gate,
      create,border,external,alpha,turn,Field.div_eq_mul_inv,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,↓reduceIte] <;> grind

theorem exact (zero : fresh A t b) :
    dense A (update A H rev d r t b) =
      create rev H H A (enter rev d r) (gate rev d r) t b := by
  funext i j
  apply one
  rintro (rfl|rfl)
  · exact zero.1 _
  exact zero.2 _

theorem preserve (low : ∀ j,A i j=0) (away : i≠t) :
    ∀ j,dense A (update A H rev d r t b) i j=0 := by
  intro j
  simp only [dense,update,left,if_neg away,low,mask,StencilPivotScalar.raw]
  grind

theorem preserveCol (low : ∀ i,A i j=0) (away : j≠b) :
    ∀ i,dense A (update A H rev d r t b) i j=0 := by
  intro i
  simp only [dense,update,right,if_neg away,low,mask,StencilPivotScalar.raw]
  grind

def agrees (M A : Nat→Nat→F) (R C : List Nat) :=
  ∀ i∈R,∀ j∈C,M i j=A i j

theorem install (old : agrees M A R C) (hd : d∈R) (hr : r∈C)
    (zero : fresh A t b) :
    agrees (create rev H H M (enter rev d r) (gate rev d r) t b)
      (dense A (update A H rev d r t b)) (t::R) (b::C) := by
  rw [StencilClipSpec.exact (rev:=rev) (d:=d) (r:=r) (H:=H) zero]
  intro i hi j hj
  have basic := old d hd r hr
  have a : i≠t → M i r=A i r := fun h=>old i ((List.mem_cons.mp hi).resolve_left h) r hr
  have c : j≠b → M d j=A d j := fun h=>old d hd j ((List.mem_cons.mp hj).resolve_left h)
  have z : i≠t → j≠b → M i j=A i j := fun h g=>old i
    ((List.mem_cons.mp hi).resolve_left h) j ((List.mem_cons.mp hj).resolve_left g)
  cases rev <;> simp only [enter,gate,create,border,external,alpha,turn,
    Bool.false_eq_true,↓reduceIte] <;> grind

variable [DecidableEq F] {s z : Store F} {w k : Nat}
theorem tick (old : agrees M (eval s) R C) (hd : d∈R) (hr : r∈C)
    (zero : fresh (eval s) t b)
    (op : FiveStoreBudget.tick w s (update (eval s) H rev d r t b)=some (z,k)) :
    agrees (create rev H H M (enter rev d r) (gate rev d r) t b)
      (eval z) (t::R) (b::C) := by
  rw [(FiveStoreBudget.tick_spec op).1]
  exact install old hd hr zero

#print axioms one
#print axioms exact
#print axioms tick
end StencilClipSpec
