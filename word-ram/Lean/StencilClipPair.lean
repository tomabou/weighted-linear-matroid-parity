import StencilClipPass
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Two consecutive dynamic streams at the fresh end of the field tape.
Both streams depend on the unmodified pre-pivot sparse store. -/
namespace StencilClipPair
open Lean.Grind StencilCode StencilPivotFrame StencilQuiet ParityMachine
open StencilRelink (Buffer)
open RollCode (Tape setI)
open TensorBlocks (Table)
open FiveStore (Store eval)
open StencilClipLane (Bits)
open StencilClipPatch (sign slot)
open StencilClipPass (slotFixed)

variable {F : Type} [Field F] [DecidableEq F] {s : Store F} {t : Table}
  {x y z : Tape F} {N w D : Nat} {H : Nat→Bool} {rev : Bool}

def left (A : Nat→Nat→F) (H : Nat→Bool) (rev : Bool) (d r row i : Nat) : F :=
  if i=row then sign F rev else StencilClipGate.mask rev (H i) (A i r) (A d r)⁻¹

def right (A : Nat→Nat→F) (H : Nat→Bool) (rev : Bool) (d r col i : Nat) : F :=
  if i=col then sign F (!rev) else StencilClipGate.mask (!rev) (H i) (A d i) (A d r)⁻¹

structure Ready (N : Nat) (H : Nat→Bool) (x : Tape F) : Prop where
  bits : Bits x N H
  row : x.ix 28<N
  col : x.ix 29<N

omit [Field F] [DecidableEq F] in
theorem Ready.keep {B E : Nat} (h : Ready N H x) (f : Kept x y B E) : Ready N H y :=
  ⟨h.bits.keep f,by rw [f.fixed _ (by unfold Fixed;decide)];exact h.row,
    by rw [f.fixed _ (by unfold Fixed;decide)];exact h.col⟩

def init : List Atom := [.mov 25 2,.inc 25]
def swap : List Atom := [.mov 24 22,.mov 22 23,.mov 23 24]
def first (t : Table) (rev : Bool) := block init ;;ₜ StencilClipPass.cmd t false rev
def second (t : Table) (rev : Bool) := block swap ;;ₜ StencilClipPass.cmd t true (!rev)
def cmd (t : Table) (rev : Bool) := first t rev ;;ₜ second t rev
def fee (t : Table) (N w : Nat) :=
  (2+StencilClipPass.fee t N w)+(3+StencilClipPass.fee t N w)

structure Left (s : Store F) (H : Nat→Bool) (rev : Bool) (x y : Tape F) (N : Nat) : Prop
    extends Kept x y (x.ix 2+1) (x.ix 2+1+N) where
  d : y.ix 22=x.ix 22
  r : y.ix 23=x.ix 23
  target : y.ix 25=x.ix 2+1+N
  data : ∀ i, i<N → y.mem (x.ix 2+1+i)=StencilClipPair.left (eval s) H rev (x.ix 22) (x.ix 23) (x.ix 28) i

structure Streams (s : Store F) (H : Nat→Bool) (rev : Bool) (x y : Tape F) (N : Nat) : Prop
    extends Kept x y (x.ix 2+1) (x.ix 2+1+N+N) where
  left : ∀ i, i<N → y.mem (x.ix 2+1+i)=StencilClipPair.left (eval s) H rev (x.ix 22) (x.ix 23) (x.ix 28) i
  right : ∀ i, i<N → y.mem (x.ix 2+1+N+i)=StencilClipPair.right (eval s) H rev (x.ix 22) (x.ix 23) (x.ix 29) i

theorem buildLeft (rev : Bool) (ready : Ready N H x) (b : Buffer t s N w D x) (room : N≤64*w*w)
    (hr : x.ix 23<N) (inv : x.mem (x.ix 2)=(eval s (x.ix 22) (x.ix 23))⁻¹) :
    ∃ y, Runs (first t rev) x y (2+StencilClipPass.fee t N w) ∧ Left s H rev x y N := by
  let z := after x init
  have p : Kept x z (x.ix 2+1) (x.ix 2+1) := by
    refine ⟨?_,fun _ _ _ => rfl⟩
    intro k h
    unfold Fixed at h
    simp [z,init,after,act,setI,put,show k≠25 by omega]
  have idx : z.ix 25=x.ix 2+1 := rfl
  have ll : z.ix 2<z.ix 25 := by rw [idx,p.front];omega
  obtain ⟨y,g,o⟩ := StencilClipPass.run false rev (ready.bits.keep p) (p.live b (by omega)) room ll (ready.keep p).row hr rfl
  have k := o.toKept
  rw [idx] at k
  refine ⟨y,(straight x init).seq g,p.trans k (by omega) (by omega),o.d,o.r,o.target,?_⟩
  intro i hi
  rw [←idx,o.data _ hi]
  change (if i=x.ix 28 then sign F rev else
    StencilClipGate.mask rev (H i) (eval s i (x.ix 23)) (x.mem (x.ix 2)))=_
  rw [inv];rfl

omit [DecidableEq F] in
theorem arrange (x : Tape F) (B : Nat) : Kept x (after x swap) B B := by
  refine ⟨?_,fun _ _ _ => rfl⟩
  intro k h
  unfold Fixed at h
  simp [swap,after,act,setI,put,show k≠22 by omega,show k≠23 by omega,show k≠24 by omega]

theorem buildRight (ready : Ready N H x) (b : Buffer t s N w D x) (room : N≤64*w*w)
    (hd : x.ix 22<N) (left : Left s H rev x y N)
    (inv : x.mem (x.ix 2)=(eval s (x.ix 22) (x.ix 23))⁻¹) :
    ∃ u, Runs (second t rev) y u (3+StencilClipPass.fee t N w) ∧ Streams s H rev x u N := by
  let z := after y swap
  have lo := lowFront b
  have f := left.toKept.trans (arrange y (x.ix 2+1+N)) (by omega) (by omega)
  have zz : z.ix 2=x.ix 2 := f.front
  have d : z.ix 22=x.ix 23 := left.r
  have r : z.ix 23=x.ix 22 := left.d
  have dest : z.ix 25=x.ix 2+1+N := left.target
  have v : z.mem (z.ix 2)=(eval s (z.ix 23) (z.ix 22))⁻¹ := by
    rw [d,r]
    exact (f.inv (by omega) lo).trans inv
  have hip : z.ix 25=StencilClipPatch.base z true := by
    change z.ix 25=z.ix 2+1+z.ix 1
    rw [dest,zz]
    change _=x.ix 2+1+(after y swap).ix 1
    rw [f.fixed 1 (by unfold Fixed;decide),b.live.factors.dim]
  obtain ⟨u,g,o⟩ := StencilClipPass.run true (!rev) (ready.bits.keep f) (f.live b (by omega)) room
    (by rw [dest,zz];omega) (ready.keep f).col (by rw [r];exact hd) hip
  have k := o.toKept
  rw [dest] at k
  refine ⟨u,(straight y swap).seq g,f.trans k (by omega) (by omega),?_,?_⟩
  · intro i hi
    exact (k.old _ (by omega) (.inl (by omega))).trans (left.data i hi)
  intro i hi
  rw [←dest,o.data i hi]
  change (if i=z.ix 29 then sign F (!rev) else
    StencilClipGate.mask (!rev) (H i) (eval s (z.ix 23) i) (z.mem (z.ix 2)))=_
  have k29 : z.ix 29=x.ix 29 := f.fixed _ (by unfold Fixed;decide)
  rw [v,d,r,k29];rfl

theorem run (rev : Bool) (ready : Ready N H x) (b : Buffer t s N w D x) (room : N≤64*w*w)
    (hd : x.ix 22<N) (hr : x.ix 23<N)
    (inv : x.mem (x.ix 2)=(eval s (x.ix 22) (x.ix 23))⁻¹) :
    ∃ y, Runs (cmd t rev) x y (fee t N w) ∧ Streams s H rev x y N := by
  obtain ⟨z,g,l⟩ := buildLeft rev ready b room hr inv
  obtain ⟨y,e,h⟩ := buildRight ready b room hd l inv
  exact ⟨y,g.seq e,h⟩

#print axioms buildLeft
#print axioms buildRight
#print axioms run
end StencilClipPair

