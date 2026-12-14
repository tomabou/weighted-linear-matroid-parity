import StencilShearOne

/-!
Fixed-code graft on an arbitrary finite support list. This is a
single WHILE over raw labels, including repeated labels. Its exact
equality with the bulk store operation uses StencilGraft.decompose:
a repeated target's later multiplier vanishes because the pivot
coordinate has already been annihilated. No sort or duplicate test.
-/
namespace StencilShearLoop
open Lean.Grind StencilCode StencilPort StencilRelink StencilShearOne
open RollCode (Tape)
open TensorBlocks (Table)
open FiveStore (Store width)
open StencilGraft (op)

structure Args {F : Type} (x : Tape F) (N D d r : Nat) (H : List Nat) : Prop where
  source : x.ix 22=d
  line : x.ix 23=r
  sourceBound : d<N
  lineBound : r<N
  area : D≤x.ix 25
  stop : x.ix 26=x.ix 25+H.length
  small : ∀ i, i∈H → i<N
  labels : ∀ k, (h : k<H.length) → x.ix (x.ix 25+k)=H[k]

variable {F : Type} [Field F] [DecidableEq F] {x y : Tape F}
  {s z : Store F} {t : Table} {N w D d r i : Nat} {H : List Nat} {col : Bool}

omit [Field F] [DecidableEq F] in
theorem tail (a : Args x N D d r (i::H)) (g : Next D x y) : Args y N D d r H := by
  have start := a.area
  refine ⟨(g.fixed _ (by omega)).trans a.source,(g.fixed _ (by omega)).trans a.line,
    a.sourceBound,a.lineBound,by rw [g.ptr];omega,?_,
    fun _ h => a.small _ (List.mem_cons_of_mem _ h),?_⟩
  · rw [g.ptr,g.fixed 26 (by omega),a.stop,List.length_cons]
    omega
  intro k h
  have read := a.labels (k+1) (by rw [List.length_cons];omega)
  rw [List.getElem_cons_succ] at read
  rw [g.ptr,g.fixed _ (by omega),show x.ix 25+1+k=x.ix 25+(k+1) by omega,read]

def cmd (t : Table) (col : Bool) := Cmd.loop 25 26 (body t col)
def count (t : Table) (w n : Nat) := n*(bodyFee t w+2)+1
def factor (t : Table) := 3000+15*(header t+8)
def fee (t : Table) (w n : Nat) := (n+1)*(factor t*w)

theorem charged (t : Table) (n : Nat) (pos : 0<w) : count t w n≤fee t w n := by
  have extra := Nat.le_mul_of_pos_right (15*(header t+8)) pos
  have step : bodyFee t w+2≤factor t*w := by
    unfold bodyFee StencilShearOne.fee StencilShearScalar.fee StencilRawRead.cost
      StencilRead.cost StencilShearApply.fee StencilShearPointer.cost StencilShearLane.fee factor
    rw [Nat.add_mul]
    omega
  unfold count fee
  rw [Nat.succ_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left n step) (Nat.le_trans (by omega) step)

theorem loop (b : Buffer t s N w D x) (room : N≤64*w*w) (a : Args x N D d r H)
    (success : FiveStore.step s (op F col d r H)=some z) :
    ∃ y, Runs (cmd t col) x y (count t w H.length) ∧ Buffer t z N w D y ∧ Frame t N D x y := by
  induction H generalizing x s with
  | nil =>
    have endPtr := a.stop
    rw [List.length_nil,Nat.add_zero] at endPtr
    have eq := StencilGraft.empty success
    subst z
    exact ⟨x,⟨_,.stop (Nat.le_of_eq endPtr),by simp [count]⟩,b,Nat.le_refl _,fun _ _ _ => rfl,
      ⟨rfl,rfl⟩,fun _ _ _ => rfl,Nat.le_refl _⟩
  | cons i H ih =>
    obtain ⟨u,head,more⟩ := StencilGraft.decompose success
    have key : x.ix (x.ix 25)=i := a.labels 0 (by simp)
    have go : x.ix 25<x.ix 26 := by rw [a.stop,List.length_cons];omega
    obtain ⟨v,⟨j,g,k⟩,p,f,r⟩ := StencilShearOne.step b room a.source a.line key
      a.sourceBound a.lineBound (a.small i List.mem_cons_self) head
    obtain ⟨y,⟨m,l,c⟩,q,e⟩ := ih p (tail a r) more
    refine ⟨y,⟨_,.again go g l,?_⟩,q,f.trans e⟩
    rw [List.length_cons,count,Nat.succ_mul]
    unfold count at c
    omega

theorem run (b : Buffer t s N w D x) (room : N≤64*w*w) (args : Args x N D d r H)
    (success : FiveStore.step s (op F col d r H)=some z) :
    ∃ y, FiveStoreBudget.tick w s (op F col d r H)=some (z,0) ∧
      Runs (cmd t col) x y (fee t w H.length) ∧ Buffer t z N w D y ∧ Frame t N D x y := by
  obtain ⟨y,e,q,f⟩ := loop b room args success
  have small := q.small
  have none : ¬(0<w ∧ w≤width z) := by omega
  refine ⟨y,?_,e.mono (charged _ _ b.live.positive),q,f⟩
  rw [FiveStoreBudget.tick,success,Option.map_some,FiveStoreBudget.rotate,ite_eq_right none]
  cases col <;> rfl

#print axioms tail
#print axioms charged
#print axioms loop
#print axioms run
end StencilShearLoop
