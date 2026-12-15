import StencilTwinStream
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Physical rank-vector ABI for one side of an installed gate.
The two vectors and both dispatch pointers are computed on the tape. -/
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

open StencilClipPass (slotFixed)
open StencilPivotOutput (Pointers pointers)
open StencilRankWrite (Arguments)
def pair (t : Table) (col : Bool) :=
  (block StencilClipPair.init ;;ₜ stream t col false) ;;ₜ stream t col true
def pairFee (t : Table) (N w : Nat) := 2+streamFee t N w+streamFee t N w

structure Ready (N : Nat) (H : Nat→Bool) (d b : Nat) (x : Tape F) : Prop where
  bits : Bits x N H
  origin : x.ix 23=d
  row : x.ix 28=b
  col : x.ix 29=b
  src : d<N
  dst : b<N

structure Pair (s : Store F) (H : Nat→Bool) (col : Bool) (d b : Nat) (x y : Tape F) (N : Nat) : Prop
    extends Kept x y (x.ix 2) (x.ix 2+1+N+N) where
  left : ∀ i, i<N → y.mem (x.ix 2+1+i)=vec (eval s) H col false d b i
  right : ∀ i, i<N → y.mem (x.ix 2+1+N+i)=vec (eval s) H col true d b i

theorem pairRun (col : Bool) (h : Ready N H d b x) (live : Buffer t s N w D x)
    (room : N≤64*w*w) :
    ∃ y, Runs (pair t col) x y (pairFee t N w) ∧ Pair s H col d b x y N := by
  let u := after x StencilClipPair.init
  have p : Kept x u (x.ix 2) (x.ix 2) := by
    refine ⟨?_,fun _ _ _ => rfl⟩
    intro k h
    unfold Fixed at h
    simp [u,StencilClipPair.init,after,act,setI,put,show k≠25 by omega]
  have start : u.ix 25=x.ix 2+1 := rfl
  have src : u.ix 23=d := h.origin
  have lo := lowFront live
  obtain ⟨z,g,r⟩ := send col false (h.bits.keep p) (p.live live (Nat.le_refl _)) room
    (by rw [start,p.front];omega) (by change x.ix 28<N;rw [h.row];exact h.dst)
    (by rw [src];exact h.src) rfl
  have mid : z.ix 25=x.ix 2+1+N := r.target
  have f : Kept x z (x.ix 2) (x.ix 2+1+N) :=
    p.trans r.toKept (by omega) (by omega)
  have hz : z.ix 23=d := r.donor.trans src
  have hz' : z.ix (slot true)=b := (r.fixed _ (slotFixed true)).trans h.col
  obtain ⟨y,k,q⟩ := send col true (h.bits.keep f) (f.live live (Nat.le_refl _)) room
    (by rw [mid,f.front];omega) (by rw [hz'];exact h.dst) (by rw [hz];exact h.src)
    (by change z.ix 25=z.ix 2+1+z.ix 1;rw [mid,f.front,f.fixed 1 (by unfold Fixed;decide),live.live.factors.dim])
  have kept := q.toKept
  rw [mid,f.front] at kept
  refine ⟨y,((straight x StencilClipPair.init).seq g).seq k,
    ⟨fun i l=>(q.fixed _ l).trans (f.fixed i l),
      fun i l edge=>(kept.old _ l edge).trans (f.old _ l (by omega))⟩,?_,?_⟩
  · intro i l
    have eq : u.ix (slot false)=b := h.row
    rw [q.earlier _ (by rw [f.front];omega) (by rw [mid];omega),←start,r.data _ l,src,eq]
  intro i l
  rw [←mid,q.data _ l,hz,hz']

def cmd (t : Table) (col : Bool) := pair t col ;;ₜ StencilPivotOutput.cmd
def fee (t : Table) (N w : Nat) := pairFee t N w+StencilPivotOutput.fee N

structure Output (t : Table) (s : Store F) (N w D : Nat) (H : Nat→Bool) (col : Bool)
    (d b : Nat) (x y : Tape F) : Prop where
  buffer : Buffer t s N w D y
  frame : StencilRelink.Frame t N D x y
  args : Arguments y (vec (eval s) H col false d b) (vec (eval s) H col true d b) N w
  tag : y.ix 17=1

omit [DecidableEq F] in
theorem result (B : Buffer t s N w D x) (p : Pair s H col d b x y N)
    (q : Pointers y z N) : Output t s N w D H col d b x z := by
  have k : Kept x z (x.ix 2) (x.ix 2+1+N+N) :=
    ⟨fun _ h => (q.fixed _ h).trans (p.fixed _ h),fun i l h => by rw [q.mem,p.old _ l h]⟩
  have lo := lowFront B
  have size := B.live.factors.rightSpace
  have left : z.ix 7=x.ix 2+1 := q.left.trans (congrArg (fun v => v+1) p.front)
  have right : z.ix 8=x.ix 2+1+N := q.right.trans (congrArg (fun v => v+1+N) p.front)
  have keep : z.ix 3=x.ix 3 := k.fixed _ (by unfold Fixed;decide)
  refine ⟨k.live B (by omega),k.frame B (by omega),⟨?_,?_⟩,q.tag⟩
  · intro i l
    rw [left]
    exact ⟨⟨by omega,.inr (by omega)⟩,by rw [q.mem,p.left i l]⟩
  intro i l
  rw [right]
  exact ⟨⟨by omega,.inr (by omega)⟩,by rw [q.mem,p.right i l]⟩

theorem charged (t : Table) (hn : 0<N) (hw : 0<w) :
    fee t N w≤StencilClipBuild.factor t*(N*w) := by
  have h := StencilClipBuild.charged t hn hw
  unfold fee pairFee streamFee
  unfold StencilPivotBuild.firstFee StencilClipBuild.secondFee StencilClipPair.fee at h
  omega

theorem run (col : Bool) (h : Ready N H d b x) (live : Buffer t s N w D x)
    (room : N≤64*w*w) :
    ∃ y, Runs (cmd t col) x y (StencilClipBuild.factor t*(N*w)) ∧ Output t s N w D H col d b x y := by
  obtain ⟨z,e,p⟩ := pairRun col h live room
  obtain ⟨y,k,q⟩ := pointers ((p.fixed 1 (by unfold Fixed;decide)).trans live.live.factors.dim)
  have hw := live.live.positive
  exact ⟨y,(e.seq k).mono (charged t (Nat.lt_of_lt_of_le hw live.live.narrow) hw),result live p q⟩

#print axioms pairRun
#print axioms charged
#print axioms run
end StencilTwin

