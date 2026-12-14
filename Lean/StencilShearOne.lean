import StencilShearPost
import StencilGraft

/-! One complete singleton-graft instruction block and the unrolled
list-element wrapper. Each element is an absolute raw label, not a
matrix address or a scalar operand supplied by the caller. -/
namespace StencilShearOne
open Lean.Grind StencilCode StencilPort StencilRelink StencilShearPost
  StencilShearScalar ParityMachine
open RollCode (Tape setI)
open TensorBlocks (Table)
open FiveStore (Store)
open StencilGraft (op)

variable {F : Type} [Field F] [DecidableEq F] {x y z : Tape F}
  {s s' : Store F} {t : Table} {N w D d r i k : Nat} {col : Bool}

def cmd (t : Table) (col : Bool) :=
  StencilShearScalar.cmd t col ;;ₜ StencilShearApply.cmd t col
def fee (t : Table) (w : Nat) := StencilShearScalar.fee t w + StencilShearApply.fee t w

omit [DecidableEq F] in
theorem big (b : Buffer t s N w D x) : 27≤D := by
  have := StencilQuiet.low t
  have := b.live.free
  have := b.live.apart
  have := b.ptr
  omega

theorem run (b : Buffer t s N w D x) (room : N≤64*w*w)
    (h : Labels x d r i) (hd : d<N) (hr : r<N) (hi : i<N)
    (ok : FiveStore.step s (op F col d r [i])=some s') :
    ∃ y, Runs (cmd t col) x y (fee t w) ∧ Buffer t s' N w D y ∧
      Frame t N D x y ∧ Persist t D x y := by
  obtain ⟨g,spec⟩ := StencilShearModel.success (col:=col) (d:=d) (r:=r) (i:=i) ok
  obtain ⟨a,e,f,m⟩ := StencilShearScalar.run b room g h hd hr hi
  have ba := f.live b
  have h' := h.keep f
  obtain ⟨y,j,k⟩ := StencilShearApply.run col ba.live ba.directory hd hi g.distinct
    h'.source h'.target
  have := big b
  refine ⟨y,e.seq j,?_,(f.frame b).trans (StencilShearPost.frame ba hi k),?_⟩
  · rw [spec,←m];exact StencilShearPost.buffer ba hd hi g k
  intro v hv
  exact (retained ba hi k v hv).trans (f.fixed _ (by unfold Saved;omega))

omit [DecidableEq F] in
theorem low (b : Buffer t s N w D x) (g : StencilQuiet.Hold x y) :
    Buffer t s N w D y ∧ Frame t N D x y := by
  have := StencilQuiet.low t
  exact ⟨⟨g.live b.live,g.indexed b.live b.directory,
    by rw [g.fixed _ (by unfold StencilQuiet.Fixed;omega)];exact b.ptr,b.small⟩,
    old (StencilDetach.unchanged b.live g) b.ptr⟩

def body (t : Table) (col : Bool) := (.atom (.get 24 25) ;;ₜ cmd t col) ;;ₜ .atom (.inc 25)
def bodyFee (t : Table) (w : Nat) := 1+fee t w+1

structure Next (D : Nat) (x y : Tape F) : Prop where
  fixed : ∀ k, k=22 ∨ k=23 ∨ k=26 ∨ D≤k → y.ix k=x.ix k
  ptr : y.ix 25=x.ix 25+1

theorem step (b : Buffer t s N w D x) (room : N≤64*w*w)
    (src : x.ix 22=d) (line : x.ix 23=r) (dst : x.ix (x.ix 25)=i)
    (hd : d<N) (hr : r<N) (hi : i<N) (ok : FiveStore.step s (op F col d r [i])=some s') :
    ∃ y, Runs (body t col) x y (bodyFee t w) ∧ Buffer t s' N w D y ∧
      Frame t N D x y ∧ Next D x y := by
  let a := act x (.get 24 25)
  have f : StencilQuiet.Hold x a := by
    refine ⟨?_,fun _ _ _ => rfl⟩
    intro k h
    unfold StencilQuiet.Fixed at h
    simp [a,act,setI,put,show k≠24 by omega]
  have init : Labels a d r i := ⟨src,line,dst⟩
  obtain ⟨ba,fr⟩ := low b f
  obtain ⟨z,g,bz,s,h⟩ := run ba room init hd hr hi ok
  let y := act z (.inc 25)
  have k : StencilQuiet.Hold z y := by
    refine ⟨?_,fun _ _ _ => rfl⟩
    intro j hj
    unfold StencilQuiet.Fixed at hj
    simp [y,act,setI,put,show j≠25 by omega]
  obtain ⟨by',sf⟩ := low bz k
  have := big b
  have := StencilQuiet.low t
  refine ⟨y,((Runs.atom x _).seq g).seq (Runs.atom z _),by',(fr.trans s).trans sf,?_,?_⟩
  · intro j hj
    have eq := h j (by omega)
    simp [y,act,setI,put,show j≠25 by omega,eq,a,show j≠24 by omega]
  change z.ix 25+1=x.ix 25+1
  rw [h _ (by omega)];rfl

#print axioms run
#print axioms step
end StencilShearOne
