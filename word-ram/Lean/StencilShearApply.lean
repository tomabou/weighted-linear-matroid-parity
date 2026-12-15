import StencilShearPointer
import RollRowFixed

/-! Concrete singleton shear at known scalar multiplier: copy the
source's physical owner, accumulate the selector weight, and update
the complete padded factor stream in place.  The sole extra scalar
is register 2, filled by StencilShearScalar.run. -/
namespace StencilShearApply
open Lean.Grind StencilCode ParityMachine StencilDirectory StencilShearPointer
  StencilShearScalar StencilIndexState
open RollCode (Tape setI setF)
open StencilShearLane (avoid)
open TensorBlocks (Table)
open StencilRankLayout (Live)
open FiveStore (Store)

variable {F : Type} [Field F] [DecidableEq F] {x y z : Tape F}
  {s : Store F} {t : Table} {p : Layout} {N w D d i j k l : Nat} {col : Bool}

omit [Field F] [DecidableEq F] in
theorem stream_low (a : Built p x) (col : Bool) (i k : Nat) : 22≤stream p col i k := by
  have := a.loU
  have := a.loV
  unfold stream vcell urow;split <;> omega

omit [Field F] [DecidableEq F] in
theorem weight_low (a : Built p x) (col : Bool) (i : Nat) : 22≤weight p col i := by
  have := a.loLeft
  have := a.loRight
  unfold weight;split <;> omega

omit [Field F] [DecidableEq F] in
theorem owner_low (a : Built p x) (col : Bool) (i : Nat) : 22≤owner p col i := by
  have := a.loL
  have := a.loR
  unfold owner;split <;> omega

omit [DecidableEq F] in
theorem separated (l : Live t s N w x) (D : Nat) (col : Bool) (hi : i<N) (j k : Nat) :
    weight (layout t N w D x) col i<stream (layout t N w D x) col j k := by
  have := l.order.left
  have := l.order.right
  have := l.order.factors
  cases col <;> simp [layout,weight,stream,vcell,urow] <;> omega

theorem unique (col : Bool) (hi : i<p.N) (hj : j<p.N) (hk : k<p.w) (hl : l<p.w)
    (eq : stream p col i k=stream p col j l) : i=j ∧ k=l := by
  cases col
  · have h : i*p.w+k=j*p.w+l := by simp [stream,urow,Nat.add_assoc] at eq;exact eq
    have u := RollRowFixed.unpair (i:=i) hk
    rw [h,RollRowFixed.unpair hl] at u
    exact ⟨(Prod.mk.inj u).1.symm,(Prod.mk.inj u).2.symm⟩
  have h : k*p.N+i=l*p.N+j := by simp [stream,vcell,Nat.add_assoc] at eq;exact eq
  have u := RollRowFixed.unpair (i:=k) hi
  rw [h,RollRowFixed.unpair hj] at u
  exact ⟨(Prod.mk.inj u).2.symm,(Prod.mk.inj u).1.symm⟩

omit [Field F] [DecidableEq F] in
theorem walk (a : Built p x) (col : Bool) (hi : i<p.N) (hk : k<p.w) :
    StencilShearLane.next col x (stream p col i k)=stream p col i (k+1) := by
  cases col
  · simp [StencilShearLane.next,stream,Nat.add_assoc]
  exact a.column hk hi

omit [Field F] [DecidableEq F] in
theorem input (a : Built p x) (len : x.ix 5=p.w) (r : Ready p col d i x y)
    (hd : d<p.N) (hi : i<p.N) (ne : d≠i) :
    StencilShearLane.Input col (stream p col d) (stream p col i) p.w y := by
  have b := persist a (y:=y) (fun _ h => r.fixed _ (by unfold Saved;omega))
  exact ⟨(r.fixed _ (by unfold Saved;decide)).trans len,r.alpha,r.src,r.dst,r.count,
    fun _ _ => stream_low a _ _ _,fun _ _ => stream_low a _ _ _,
    fun _ hk => walk b _ hd hk,fun _ hk => walk b _ hi hk,
    fun _ hk _ hl eq => ne (unique col hd hi hk hl eq).1,
    fun _ hk _ hl eq => (unique col hi hi hk hl eq).2⟩

def finish := .part (.atom .zero) ;;ₜ block [.add 10,.store 16 16,.save 15 14]
structure Changed (x y : Tape F) : Prop where
  index : ∀ k, k≠x.ix 15 → y.ix k=x.ix k
  memory : ∀ k, 0<k → k≠x.ix 16 → y.mem k=x.mem k
  owner : y.ix (x.ix 15)=x.ix 14
  weight : y.mem (x.ix 16)=x.mem (x.ix 16)+x.mem 2

theorem update (wlo : 0<x.ix 16) (alpha : x.ix 10=2) :
    ∃ y, Runs finish x y 4 ∧ Changed x y := by
  refine ⟨_,(part (RollCode.Runs.atom x .zero)).seq (straight _ _),?_,?_,?_,?_⟩
  · intro k ne
    simp [RollCode.act,setF,after,act,setI,put,ne]
  · intro k lo ne
    simp [RollCode.act,setF,after,act,setI,put,ne,show k≠0 by omega]
  · simp [RollCode.act,setF,after,act,setI,put]
  simp only [RollCode.act,setF,after,act,setI,put,alpha,Nat.reduceEqDiff,ite_true,ite_false,
    show x.ix 16≠0 by omega]
  grind

structure Result (p : Layout) (col : Bool) (d i : Nat) (x y : Tape F) : Prop where
  fixed : ∀ k, Saved k → k≠owner p col i → y.ix k=x.ix k
  stable : ∀ k, 0<k → k≠weight p col i → avoid (stream p col i) p.w k → y.mem k=x.mem k
  pointer : y.ix (owner p col i)=x.ix (owner p col d)
  coeff : y.mem (weight p col i)=x.mem (weight p col i)+x.mem 2
  values : ∀ k, k<p.w → y.mem (stream p col i k)=
    x.mem (stream p col i k)+x.mem 2*x.mem (stream p col d k)

def cmd (t : Table) (col : Bool) :=
  (StencilShearPointer.cmd t col ;;ₜ StencilShearLane.cmd col) ;;ₜ finish
def fee (t : Table) (w : Nat) := StencilShearPointer.cost t+StencilShearLane.fee w+4

theorem run (col : Bool) (p : Live t s N w x) (q : Indexed t N w D x)
    (hd : d<N) (hi : i<N) (ne : d≠i) (ld : x.ix 22=d) (li : x.ix 24=i) :
    ∃ y, Runs (cmd t col) x y (fee t w) ∧ Result (layout t N w D x) col d i x y := by
  let u := layout t N w D x
  obtain ⟨a,e,r⟩ := StencilShearPointer.run col q hd hi ld li
  have input' := input q.built p.factors.inner r hd hi ne
  obtain ⟨b,f,k⟩ := StencilShearLane.run input'
  have alpha := (k.fixed _ (by unfold StencilShearLane.fixed;decide)).trans r.alpha
  have code := (k.fixed _ (by unfold StencilShearLane.fixed;decide)).trans r.code
  have ptr : b.ix 15=owner u col i :=
    (k.fixed _ (by unfold StencilShearLane.fixed;decide)).trans r.ptr
  have wt : b.ix 16=weight u col i :=
    (k.fixed _ (by unfold StencilShearLane.fixed;decide)).trans r.val
  have lo : 22≤weight u col i := weight_low q.built _ _
  obtain ⟨y,g,h⟩ := update (by omega) alpha
  have apart (j l : Nat) : weight u col i<stream u col j l := separated p D col hi j l
  have flag : avoid (stream u col i) u.w 2 := fun j _ => by have := apart i j;omega
  have low := k.stable 2 (by decide) flag
  refine ⟨y,(e.seq f).seq g,?_,?_,?_,?_,?_⟩
  · intro j hj nj
    rw [h.index _ (by rw [ptr];exact nj),k.fixed _ (by unfold Saved at hj;unfold StencilShearLane.fixed;omega),
      r.fixed _ hj]
  · intro j l nj oj
    rw [h.memory _ l (by rw [wt];exact nj),k.stable _ l oj,r.mem]
  · exact (congrArg y.ix ptr.symm).trans (h.owner.trans code)
  · have wgt := h.weight
    rw [wt,low,k.stable _ (by omega) (fun j _ => Nat.ne_of_lt (apart i j)),r.mem] at wgt
    exact wgt
  intro j hj
  have a1 := apart i j
  have value := k.done j hj
  rw [r.mem] at value
  exact (h.memory _ (Nat.lt_trans (by omega) a1) (by rw [wt];exact Nat.ne_of_gt a1)).trans value

#print axioms unique
#print axioms input
#print axioms run
end StencilShearApply
