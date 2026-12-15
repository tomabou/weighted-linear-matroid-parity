import StencilClipPair
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Install the two actual vector addresses and the runtime selector
for rank dispatch. The source and destination arrays need no caller
allocation: the former begin just above the allocation frontier, the
latter already end below it. -/
namespace StencilClipOutput
open Lean.Grind StencilCode StencilQuiet StencilPivotFrame StencilClipPair
  ParityMachine
open StencilRelink (Buffer)
open RollCode (Tape setI)
open TensorBlocks (Table)
open FiveStore (Store eval)
open StencilRankWrite (Arguments)

variable {F : Type} [Field F] [DecidableEq F] {s : Store F} {t : Table}
  {x y z : Tape F} {N w D d r i j : Nat} {H : Nat→Bool} {rev : Bool}

open StencilPivotOutput (Pointers pointers)

structure Output (t : Table) (s : Store F) (N w D : Nat) (H : Nat→Bool) (rev : Bool) (d r i j : Nat) (x y : Tape F) : Prop where
  buffer : Buffer t s N w D y
  frame : StencilRelink.Frame t N D x y
  args : Arguments y (left (eval s) H rev d r i) (right (eval s) H rev d r j) N w
  tag : y.ix 17=1

omit [DecidableEq F] in
theorem Output.prepend (b : StencilRelink.Frame t N D x y) (h : Output t s N w D H rev d r i j y z) :
    Output t s N w D H rev d r i j x z := ⟨h.buffer,b.trans h.frame,h.args,h.tag⟩

omit [DecidableEq F] in
theorem result (b : Buffer t s N w D x) (p : Streams s H rev x y N) (q : Pointers y z N) :
    Output t s N w D H rev (x.ix 22) (x.ix 23) (x.ix 28) (x.ix 29) x z := by
  have k : Kept x z (x.ix 2+1) (x.ix 2+1+N+N) :=
    ⟨fun _ h => (q.fixed _ h).trans (p.fixed _ h),fun i l h => by rw [q.mem,p.old _ l h]⟩
  have lo := lowFront b
  have size := b.live.factors.rightSpace
  have left : z.ix 7=x.ix 2+1 := q.left.trans (congrArg (fun v => v+1) p.front)
  have right : z.ix 8=x.ix 2+1+N := q.right.trans (congrArg (fun v => v+1+N) p.front)
  have keep : z.ix 3=x.ix 3 := k.fixed _ (by unfold Fixed;decide)
  refine ⟨k.live b (by omega),k.frame b (by omega),⟨?_,?_⟩,q.tag⟩
  · intro i l
    rw [left]
    exact ⟨⟨by omega,.inr (by omega)⟩,by rw [q.mem,p.left i l]⟩
  intro i l
  rw [right]
  exact ⟨⟨by omega,.inr (by omega)⟩,by rw [q.mem,p.right i l]⟩

theorem run (b : Buffer t s N w D x) (p : Streams s H rev x y N) :
    ∃ z, Runs StencilPivotOutput.cmd y z (StencilPivotOutput.fee N) ∧ Output t s N w D H rev (x.ix 22) (x.ix 23) (x.ix 28) (x.ix 29) x z := by
  have n : y.ix 1=N := (p.fixed _ (by unfold Fixed;decide)).trans b.live.factors.dim
  obtain ⟨z,e,h⟩ := pointers n
  exact ⟨z,e,result b p h⟩

#print axioms pointers
#print axioms run
end StencilClipOutput

