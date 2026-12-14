import StencilTwin
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! One signed operand of the masked-copy update. Unit operands run
the very same sparse lane at scalar zero, and stamp their single
nonzero at the destination. Non-unit operands read the current store. -/
namespace StencilTwin
open Lean.Grind StencilCode StencilPivotFrame StencilQuiet StencilClipLane
  StencilShearModel ParityMachine
open StencilClipPatch (slot sign base)
open StencilRelink (Buffer)
open RollCode (Tape setF setI)
open TensorBlocks (Table)
open FiveStore (Store eval)
set_option maxHeartbeats 1100000
set_option maxRecDepth 6300

variable {F : Type} [Field F] [DecidableEq F] {s : Store F} {t : Table}
  {x y z u : Tape F} {N w D d b : Nat} {col right : Bool} {H : Nat→Bool}

def scalar (unit : Bool) : Cmd :=
  .part (.gates 0 [.minus 0 0,.one,.minus 0 1]) ;;ₜ
    .part (.atom (.store 2 (if unit then 0 else 2)))

structure Scalar (x y : Tape F) (unit : Bool) : Prop where
  fixed : y.ix=x.ix
  far : ∀ k,3≤k → k≠x.ix 2 → y.mem k=x.mem k
  value : y.mem (x.ix 2)=if unit then 0 else -1

omit [DecidableEq F] in
theorem Scalar.keep (p : Scalar x y col) : Kept x y (x.ix 2) (x.ix 2+1) :=
  ⟨fun k _=>congrFun p.fixed k,fun k l h=>p.far k l (by omega)⟩

theorem scalarRun (x : Tape F) (unit : Bool) :
    ∃ y, Runs (scalar unit) x y 4 ∧ Scalar x y unit := by
  let z := setF (setF (setF x 0 (x.mem 0-x.mem 0)) 1 1) 2 (x.mem 0-x.mem 0-1)
  have g : RollCode.Eval (.gates 0 [.minus 0 0,.one,.minus 0 1]) x z 3 := by
    apply RollCode.Eval.gates (f:=z.mem)
    simp [z,setF,TensorTape.run,TensorTape.eval,put]
  refine ⟨_,⟨_,.seq (.part g) (.part (.atom _ _)),Nat.le_refl _⟩,rfl,?_,?_⟩
  · intro k h e
    simp [RollCode.act,z,setF,put,e,show k≠2 by omega,show k≠1 by omega,show k≠0 by omega]
  cases unit <;> simp [RollCode.act,z,setF,put] <;> grind

def stream (t : Table) (col right : Bool) :=
  scalar (decide (col=right)) ;;ₜ (if col=right then StencilClipPass.cmd t right true
    else StencilClipLane.cmd t right col)
def streamFee (t : Table) (N w : Nat) := 4+StencilClipPass.fee t N w

structure Sent (s : Store F) (H : Nat→Bool) (col right : Bool) (x y : Tape F) (N : Nat) : Prop
    extends Kept x y (x.ix 2) (x.ix 25+N) where
  donor : y.ix 23=x.ix 23
  target : y.ix 25=x.ix 25+N
  earlier : ∀ k,x.ix 2<k → k<x.ix 25 → y.mem k=x.mem k
  data : ∀ i, i<N → y.mem (x.ix 25+i)=vec (eval s) H col right (x.ix 23) (x.ix (slot right)) i

omit [DecidableEq F] in
theorem combine (lo : 3≤x.ix 2) (hi : x.ix 2<x.ix 25)
    (q : Scalar x y (decide (col=right))) (p : Kept y z (y.ix 25) (y.ix 25+N))
    (src : z.ix 23=y.ix 23) (dst : z.ix 25=y.ix 25+N)
    (data : ∀ i,i<N → z.mem (y.ix 25+i)=vec (eval s) H col right (y.ix 23) (y.ix (slot right)) i) :
    Sent s H col right x z N := by
  rw [q.fixed] at p src dst data
  refine ⟨⟨fun k h=>(p.fixed _ h).trans (congrFun q.fixed _),?_⟩,src,dst,?_,data⟩
  · intro k a edge
    exact (p.old _ a (by omega)).trans (q.far _ a (by omega))
  intro k a e
  exact (p.old _ (by omega) (.inl e)).trans (q.far _ (by omega) (by omega))

theorem send (col right : Bool) (bits : Bits x N H) (b : Buffer t s N w D x)
    (room : N≤64*w*w) (hi : x.ix 2<x.ix 25) (hd : x.ix (slot right)<N)
    (hr : x.ix 23<N) (atBase : x.ix 25=base x right) :
    ∃ y, Runs (stream t col right) x y (streamFee t N w) ∧ Sent s H col right x y N := by
  have lo := lowFront b
  obtain ⟨z,g,q⟩ := scalarRun x (decide (col=right))
  have bits' := bits.keep q.keep
  have b' := q.keep.live b (Nat.le_refl _)
  have upper : z.ix 2<z.ix 25 := by rw [q.fixed];exact hi
  have valid : z.ix 23<N := by rw [q.fixed];exact hr
  have scalar' : z.mem (z.ix 2)=(if decide (col=right) then 0 else -1) := by
    rw [q.fixed,q.value]
  unfold stream
  split
  next same =>
    obtain ⟨y,e,o⟩ := StencilClipPass.run right true bits' b' room upper
      (by rw [q.fixed];exact hd) valid (by unfold base at *;rw [q.fixed];exact atBase)
    refine ⟨y,g.seq e,combine lo hi q o.toKept o.r o.target ?_⟩
    intro i h
    rw [o.data _ h]
    simp only [StencilClipPass.result,sign,value,vec,StencilClipGate.mask,StencilPivotScalar.raw,
      same,scalar',decide_true,↓reduceIte]
    grind
  next diff =>
    obtain ⟨y,e,o⟩ := StencilClipLane.run right col bits' b' room upper valid
    refine ⟨y,(g.seq e).mono (by unfold streamFee StencilClipPass.fee;omega),
      combine lo hi q o.toKept o.r o.target ?_⟩
    intro i h
    rw [o.data _ h]
    simp only [value,entry,vec,StencilClipGate.mask,StencilPivotScalar.raw,scalar',if_neg diff,
      decide_eq_true_eq]
    grind

#print axioms scalarRun
#print axioms send
end StencilTwin

