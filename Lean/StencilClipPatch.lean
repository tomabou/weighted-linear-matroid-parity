import StencilClipLane
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! User slots and index-mask cursor never overlap. After streaming N
outputs, rewind the pointer by copying the field frontier, add N for
the second vector, then seek to the one signed border coordinate. -/
namespace StencilClipPatch
open Lean.Grind StencilCode StencilPivotScalar StencilPivotFrame StencilQuiet ParityMachine
open StencilRelink (Buffer)
open RollCode (Tape setF setI)
open TensorBlocks (Table)
open FiveStore (Store)
variable {F : Type} [Field F] [DecidableEq F] {x y z : Tape F} {col scale : Bool}
  {N : Nat}

def sign (F : Type) [Field F] (scale : Bool) : F := if scale then -1 else 1

def signed (scale : Bool) : Cmd :=
  .part (.gates 0 [.minus 0 0,.one,.minus 0 1]) ;;ₜ
    .part (.atom (.store 26 (if scale then 2 else 1)))

theorem stamp (x : Tape F) (scale : Bool) :
    ∃ y, Runs (signed scale) x y 4 ∧ Written x y (x.ix 26) (sign F scale) := by
  let z := setF (setF (setF x 0 (x.mem 0-x.mem 0)) 1 1) 2 (x.mem 0-x.mem 0-1)
  have g : RollCode.Eval (.gates 0 [.minus 0 0,.one,.minus 0 1]) x z 3 := by
    apply RollCode.Eval.gates (f:=z.mem)
    simp [z,setF,TensorTape.run,TensorTape.eval,put]
  refine ⟨_,⟨_,.seq (.part g) (.part (.atom _ _)),Nat.le_refl _⟩,
    fun _ _ => rfl,?_,?_⟩
  · intro k h e
    simp [RollCode.act,z,setF,put,e,show k≠2 by omega,show k≠1 by omega,show k≠0 by omega]
  cases scale <;> simp [sign,RollCode.act,z,setF,put] <;> grind

def slot (col : Bool) := if col then 29 else 28
def base (x : Tape F) (col : Bool) := if col then x.ix 2+1+x.ix 1 else x.ix 2+1

def prep : List Atom := [.mov 26 2,.inc 26]
def offset (col : Bool) := if col then StencilBump.cmd 26 1 else Cmd.skip
def cmd (col : Bool) := (block prep ;;ₜ offset col) ;;ₜ StencilBump.cmd 26 (slot col)

structure Cursor (x y : Tape F) (col : Bool) : Prop where
  mem : y.mem=x.mem
  value : y.ix 26=base x col+x.ix (slot col)
  fixed : ∀ k, k≠7 → k≠26 → y.ix k=x.ix k

theorem start (x : Tape F) (col : Bool) :
    ∃ y, Runs (block prep ;;ₜ offset col) x y (2+(4*x.ix 1+2)) ∧
      y.mem=x.mem ∧ y.ix 26=base x col ∧ ∀ k, k≠7 → k≠26 → y.ix k=x.ix k := by
  let z := after x prep
  have p : Runs (block prep) x z 2 := straight x _
  have fixed (k : Nat) (h : k≠26) : z.ix k=x.ix k := by simp [z,prep,after,act,setI,put,h]
  cases col
  · exact ⟨z,p.seq ⟨_,.skip _,Nat.zero_le _⟩,rfl,rfl,fun k _ h=>fixed k h⟩
  obtain ⟨y,q,g⟩ := StencilBump.run (by decide : 26≠7) (by decide) (by decide) (fixed 1 (by decide))
  exact ⟨y,p.seq q,g.mem,g.value,fun k a b=>(g.fixed k a b).trans (fixed k b)⟩

theorem run (x : Tape F) (col : Bool) (n : x.ix 1=N) (bound : x.ix (slot col)<N) :
    ∃ y, Runs (cmd col) x y (8*N+6) ∧ Cursor x y col := by
  obtain ⟨z,p,a,b,g⟩ := start x col
  have e : slot col≠7 := by cases col<;>decide
  have f : slot col≠26 := by cases col<;>decide
  obtain ⟨y,q,h⟩ := StencilBump.run (by decide : 26≠7) e (Ne.symm f) (g _ e f)
  exact ⟨y,(p.seq q).mono (by unfold StencilBump.fee;omega),h.mem.trans a,
    by rw [h.value,b],fun k l m=>(h.fixed k l m).trans (g k l m)⟩

#print axioms stamp
#print axioms run
end StencilClipPatch
