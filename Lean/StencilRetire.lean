import StencilDetach

/-!
Compile retirement on either side. Only the retiring label's descriptor
address is passed in slot 20. The code builds *both* rank operands and
clears the affected slots, appends the rank update, then executes the
same threshold check as a direct rank update.
-/
namespace StencilRetire
open Lean.Grind StencilCode StencilPort StencilRankLayout StencilIndexState StencilDetach
  StencilQuiet ParityMachine
open RollCode (Tape setI)
open FiveStore (Store width)
open FiveStoreBudget (tick)
open TensorBlocks (Table)
open RollKernel (Recipe)

variable {F : Type} [Field F] [DecidableEq F] {x y z : Tape F}
  {s : Store F} {col : Bool} {d i N w D j q e : Nat} {t : Table} {sh : TensorAVZ.Shape}

def assign (col : Bool) : List Atom :=
  if col then [.mov 8 7,.mov 7 2] else [.mov 8 2]

theorem wire (r : Prepared t s col N w D d x y) :
    ∃ z, Runs (block (assign col)) y z 2 ∧ Hold y z ∧
      StencilRankWrite.Arguments z (u s d col) (v s d col) N w := by
  have lo := RollRowRoute.floor t
  have space := r.live.factors.reserve
  have wide := r.live.factors.rightSpace
  have outside (i : Nat) : StencilRankWrite.Outside y N w (y.ix 2+i) :=
    ⟨by omega,Or.inr (by omega)⟩
  have right (i : Nat) : StencilRankWrite.Outside y N w (y.ix 7+i) :=
    ⟨by rw [r.marker];omega,Or.inr (by rw [r.marker];omega)⟩
  refine ⟨_,(straight y (assign col)).mono (by cases col <;> decide),⟨?_,?_⟩,?_⟩
  · intro k h
    unfold Fixed at h
    cases col <;> simp [assign,after,act,setI,put,show k≠7 by omega,show k≠8 by omega]
  · cases col <;> intros <;> rfl
  have taken (i : Nat) (hi : i<N) : y.mem (y.ix 7+i)=FiveStore.takeCoeff
      (StencilPullBank.side s col) d i := by rw [r.marker];exact r.coeff i hi
  cases col
  · exact ⟨fun i hi => ⟨right i,taken i hi⟩,fun i hi => ⟨outside i,r.sample i hi⟩⟩
  exact ⟨fun i hi => ⟨outside i,r.sample i hi⟩,fun i hi => ⟨right i,taken i hi⟩⟩

omit [Field F] [DecidableEq F] in
theorem width_eq (s : Store F) (d : Nat) (col : Bool) :
    width (cleared s d col)=width s := by cases col <;> rfl

theorem exactTick (s : Store F) (d w : Nat) (col : Bool) :
    tick w s (op F d col)=tick w (cleared s d col) (.rank (u s d col) (v s d col)) := by
  rw [tick,operation,tick,FiveStore.step]
  cases col <;> rfl

structure Return (t : Table) (N w D j : Nat) (x y : Tape F) : Prop where
  frame : Stay t N x y
  bit : j≤1
  ready : Eligible t N w D y
  same : j=0 → Indexed t N w D y
  fresh : 0<j → StencilTickRead.After t N w y

omit [Field F] [DecidableEq F] in
theorem returnFrom (q : Indexed t N w D z) (r : Stay t N x z)
    (h : StencilTickRead.Effect t N w j z y) : Return t N w D j x y :=
  ⟨r.trans h.toStay,h.bit,kept q.eligible h,fun e => noReset q (by rw [←e];exact h),h.moved⟩

variable (a : Recipe sh q e)

def cmd (col : Bool) := (StencilDetach.cmd a.tab col ;;ₜ block (assign col)) ;;ₜ StencilTick.cmd a
def fee (N w j : Nat) := 1300*(N*w)+j*StencilRepeat.fee a N

theorem charged (pn : 0<N) (pw : 0<w) (j : Nat) :
    StencilDetach.fee N w+2+StencilTick.fee a N w j ≤ fee a N w j := by
  have := Nat.le_mul_of_pos_right N pw
  unfold StencilDetach.fee StencilGather.fee StencilGather.cellCost StencilSlice.cost
    StencilPullBank.fee StencilPullLoop.cost StencilTick.fee fee
  simp only [Nat.mul_add N,←Nat.mul_assoc N 1072]
  rw [Nat.mul_comm N 1072,Nat.mul_assoc 1072]
  omega

theorem run (col : Bool) (hu : w≤TensorAVZ.middle sh N) (room : N≤64*w*w)
    (p : Live a.tab s N w x) (idx : Indexed a.tab N w D x)
    (lt : width s<w) (hd : d<N) (key : x.ix 20=D+d*9) :
    ∃ y s' j, tick w s (op F d col)=some (s',j) ∧
      Runs (cmd a col) x y (fee a N w j) ∧
      Live a.tab s' N w y ∧ width s'<w ∧ Return a.tab N w D j x y := by
  obtain ⟨z,g,r⟩ := StencilDetach.run col p idx room hd key
  obtain ⟨b,h,f,args⟩ := wire r
  have m := f.live r.live
  have k := f.indexed r.live r.idx
  obtain ⟨y,s',j,eq,l,v',n,out⟩ := StencilTickRead.run a hu m
    (by rw [width_eq];exact lt) args
  have pos := Nat.lt_of_lt_of_le p.positive p.narrow
  exact ⟨y,s',j,(exactTick s d w col).trans eq,
    ((g.seq h).seq l).mono (charged a pos p.positive j),v',n,
    returnFrom k (r.frame.trans (unchanged r.live f)) out⟩

#print axioms wire
#print axioms exactTick
#print axioms charged
#print axioms run
end StencilRetire
