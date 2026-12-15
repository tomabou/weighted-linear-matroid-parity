import WordFieldGate
namespace WordField.Gate
open Lean.Grind StencilCode StencilPivotFrame StencilQuiet ParityMachine StencilPort
open StencilRelink (Buffer)
open RollCode (Tape setI)
open TensorBlocks (Table)
open FiveStore (Store eval)
open StencilClipLane (Bits)
open StencilClipPatch (sign slot)
open StencilClipPass (slotFixed)
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] [DecidableEq F] {s : Store F} {t : Table}
  {x y z : Tape F} {N w D : Nat} {H K : Nat→Bool} {rev border : Bool}

open StencilClipPair (init swap arrange)
def left (A : Nat→Nat→F) (H : Nat→Bool) (rev border : Bool) (d r row i : Nat) : F :=
  if border ∧ i=row then sign F rev else StencilClipGate.mask rev (H i) (A i r) (A d r)⁻¹
def right (A : Nat→Nat→F) (K : Nat→Bool) (rev border : Bool) (d r col i : Nat) : F :=
  if border ∧ i=col then sign F (!rev) else StencilClipGate.mask (!rev) (K i) (A d i) (A d r)⁻¹

structure Ready (N : Nat) (H K : Nat→Bool) (x : Tape F) : Prop where
  bits : Bits x N H
  alt : Bits (flip x) N K
  row : x.ix 28<N
  col : x.ix 29<N

theorem Ready.keep {B E : Nat} (h : Ready N H K x) (f : Kept x y B E) : Ready N H K y :=
  ⟨h.bits.keep f,h.alt.keep (turnKept f),by rw [f.fixed _ (by unfold Fixed;decide)];exact h.row,
    by rw [f.fixed _ (by unfold Fixed;decide)];exact h.col⟩

def first (t : Table) (rev border : Bool) := block init ;;ₜ lane t false rev border
def second (t : Table) (rev border : Bool) :=
  ((block swap ;;ₜ block exchange) ;;ₜ lane t true (!rev) border) ;;ₜ block exchange
def cmd (t : Table) (rev border : Bool) := first t rev border ;;ₜ second t rev border
def fee (t : Table) (N w : Nat) :=
  (2+StencilClipPass.fee t N w)+((3+3)+StencilClipPass.fee t N w+3)
structure Left (s : Store F) (H : Nat→Bool) (rev border : Bool) (x y : Tape F) (N : Nat) : Prop
    extends Kept x y (x.ix 2+1) (x.ix 2+1+N) where
  d : y.ix 22=x.ix 22
  r : y.ix 23=x.ix 23
  target : y.ix 25=x.ix 2+1+N
  data : ∀ i, i<N → y.mem (x.ix 2+1+i)=Gate.left (eval s) H rev border (x.ix 22) (x.ix 23) (x.ix 28) i

structure Streams (s : Store F) (H K : Nat→Bool) (rev border : Bool) (x y : Tape F) (N : Nat) : Prop
    extends Kept x y (x.ix 2+1) (x.ix 2+1+N+N) where
  left : ∀ i, i<N → y.mem (x.ix 2+1+i)=Gate.left (eval s) H rev border (x.ix 22) (x.ix 23) (x.ix 28) i
  right : ∀ i, i<N → y.mem (x.ix 2+1+N+i)=Gate.right (eval s) K rev border (x.ix 22) (x.ix 23) (x.ix 29) i


theorem buildLeft (rev border : Bool) (ready : Ready N H K x) (b : Buffer t s N w D x) (room : N≤64*w*w)
    (hr : x.ix 23<N) (inv : x.mem (x.ix 2)=(eval s (x.ix 22) (x.ix 23))⁻¹) :
    ∃ y, Runs (first t rev border) x y (2+StencilClipPass.fee t N w) ∧ Left s H rev border x y N := by
  let z := after x init
  have p : Kept x z (x.ix 2+1) (x.ix 2+1) := by
    refine ⟨?_,fun _ _ _ => rfl⟩
    intro k h
    unfold Fixed at h
    simp [z,init,after,act,setI,put,show k≠25 by omega]
  have idx : z.ix 25=x.ix 2+1 := rfl
  have ll : z.ix 2<z.ix 25 := by rw [idx,p.front];omega
  obtain ⟨y,g,o⟩ := side false rev border (ready.bits.keep p) (p.live b (by omega)) room ll (ready.keep p).row hr rfl
  have k := o.toKept
  rw [idx] at k
  refine ⟨y,(straight x init).seq g,p.trans k (by omega) (by omega),o.d,o.r,o.target,?_⟩
  intro i hi
  rw [←idx,o.data _ hi]
  change (if border ∧ i=x.ix 28 then sign F rev else
    StencilClipGate.mask rev (H i) (eval s i (x.ix 23)) (x.mem (x.ix 2)))=_
  rw [inv];rfl

theorem buildRight (ready : Ready N H K x) (b : Buffer t s N w D x) (room : N≤64*w*w)
    (hd : x.ix 22<N) (left : Left s H rev border x y N)
    (inv : x.mem (x.ix 2)=(eval s (x.ix 22) (x.ix 23))⁻¹) :
    ∃ u, Runs (second t rev border) y u ((3+3)+StencilClipPass.fee t N w+3) ∧ Streams s H K rev border x u N := by
  let z := after y swap
  have lo := lowFront b
  have f := left.toKept.trans (arrange y (x.ix 2+1+N)) (by omega) (by omega)
  have zz : z.ix 2=x.ix 2 := f.front
  have d : z.ix 22=x.ix 23 := left.r
  have r : z.ix 23=x.ix 22 := left.d
  have dest : z.ix 25=x.ix 2+1+N := left.target
  have v : (flip z).mem ((flip z).ix 2)=(eval s ((flip z).ix 23) ((flip z).ix 22))⁻¹ := by
    change z.mem (z.ix 2)=(eval s (z.ix 23) (z.ix 22))⁻¹
    rw [d,r]
    exact (f.inv (by omega) lo).trans inv
  have hip : z.ix 25=StencilClipPatch.base z true := by
    change z.ix 25=z.ix 2+1+z.ix 1
    rw [dest,zz]
    change _=x.ix 2+1+(after y swap).ix 1
    rw [f.fixed 1 (by unfold Fixed;decide),b.live.factors.dim]
  have hi : (flip z).ix 2<(flip z).ix 25 := by change z.ix 2<z.ix 25;rw [dest,zz];omega
  obtain ⟨u,g,o⟩ := side true (!rev) border (ready.alt.keep (turnKept f)) (turn (f.live b (by omega))) room
    hi (ready.keep f).col (by change z.ix 23<N;rw [r];exact hd) hip
  have k : Kept z (flip u) (z.ix 25) (z.ix 25+N) := unturn o.toKept
  rw [dest] at k
  refine ⟨flip u,(((straight y swap).seq (straight z exchange)).seq g).seq (straight u exchange),f.trans k (by omega) (by omega),?_,?_⟩
  · intro i hi
    exact (k.old _ (by omega) (.inl (by omega))).trans (left.data i hi)
  intro i hi
  change u.mem _=_
  rw [←dest,show z.ix 25=(flip z).ix 25 from rfl,o.data i hi]
  change (if border ∧ i=z.ix 29 then sign F (!rev) else
    StencilClipGate.mask (!rev) (K i) (eval s (z.ix 23) i) (z.mem (z.ix 2)))=_
  have k29 : z.ix 29=x.ix 29 := f.fixed _ (by unfold Fixed;decide)
  rw [show z.mem (z.ix 2)=(eval s (z.ix 23) (z.ix 22))⁻¹ from v,d,r,k29];rfl


theorem run (rev border : Bool) (ready : Ready N H K x) (b : Buffer t s N w D x) (room : N≤64*w*w)
    (hd : x.ix 22<N) (hr : x.ix 23<N)
    (inv : x.mem (x.ix 2)=(eval s (x.ix 22) (x.ix 23))⁻¹) :
    ∃ y, Runs (cmd t rev border) x y (fee t N w) ∧ Streams s H K rev border x y N := by
  obtain ⟨z,g,l⟩ := buildLeft rev border ready b room hr inv
  obtain ⟨y,e,h⟩ := buildRight ready b room hd l inv
  exact ⟨y,g.seq e,h⟩


#print axioms run
end WordField.Gate
