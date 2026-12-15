import StencilPivotPair
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Install the two actual vector addresses and the runtime selector
for rank dispatch. The source and destination arrays need no caller
allocation: the former begin just above the allocation frontier, the
latter already end below it. -/
namespace StencilPivotOutput
open Lean.Grind StencilCode StencilQuiet StencilPivotFrame StencilPivotPair
  ParityMachine
open StencilRelink (Buffer)
open RollCode (Tape setI)
open TensorBlocks (Table)
open FiveStore (Store eval)
open StencilRankWrite (Arguments)

variable {F : Type} [Field F] [DecidableEq F] {s : Store F} {t : Table}
  {x y z : Tape F} {N w D d r : Nat}

def start : List Atom := [.mov 8 2,.inc 8]
def stop : List Atom := [.mov 7 2,.inc 7,.set 17 1]
def cmd := (block start ;;ₜ StencilBump.cmd 8 1) ;;ₜ block stop
def fee (N : Nat) := 2+(4*N+2)+3

structure Pointers (x y : Tape F) (N : Nat) : Prop where
  fixed : ∀ k, Fixed k → y.ix k=x.ix k
  mem : y.mem=x.mem
  left : y.ix 7=x.ix 2+1
  right : y.ix 8=x.ix 2+1+N
  tag : y.ix 17=1

theorem pointers (n : x.ix 1=N) :
    ∃ y, Runs cmd x y (fee N) ∧ Pointers x y N := by
  let u := after x start
  have m : u.ix 1=N := n
  obtain ⟨z,e,h⟩ := StencilBump.run (by decide : 8≠7) (by decide) (by decide) m
  refine ⟨_,((straight x start).seq e).seq (straight z stop),?_,h.mem,
    ?_,?_,rfl⟩
  · intro k lo
    unfold Fixed at lo
    simpa [u,start,stop,after,act,setI,put,show k≠7 by omega,show k≠8 by omega,
      show k≠17 by omega] using h.fixed k (by omega) (by omega)
  · change z.ix 2+1=x.ix 2+1
    rw [h.fixed 2 (by decide) (by decide)]
    rfl
  exact h.value

structure Output (t : Table) (s : Store F) (N w D d r : Nat) (x y : Tape F) : Prop where
  buffer : Buffer t s N w D y
  frame : StencilRelink.Frame t N D x y
  args : Arguments y (FivePivot.left (eval s) d r) (FivePivot.right (eval s) d r) N w
  tag : y.ix 17=1

omit [DecidableEq F] in
theorem Output.prepend (b : StencilRelink.Frame t N D x y) (h : Output t s N w D d r y z) :
    Output t s N w D d r x z := ⟨h.buffer,b.trans h.frame,h.args,h.tag⟩

omit [DecidableEq F] in
theorem result (b : Buffer t s N w D x) (p : Streams s x y N) (q : Pointers y z N) :
    Output t s N w D (x.ix 22) (x.ix 23) x z := by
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

theorem run (b : Buffer t s N w D x) (p : Streams s x y N) :
    ∃ z, Runs cmd y z (fee N) ∧ Output t s N w D (x.ix 22) (x.ix 23) x z := by
  have n : y.ix 1=N := (p.fixed _ (by unfold Fixed;decide)).trans b.live.factors.dim
  obtain ⟨z,e,h⟩ := pointers n
  exact ⟨z,e,result b p h⟩

#print axioms pointers
#print axioms run
end StencilPivotOutput
