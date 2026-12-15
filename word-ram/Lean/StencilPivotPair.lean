import StencilPivotPass
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Two consecutive dynamic streams at the fresh end of the field tape.
Both streams depend on the unmodified pre-pivot sparse store. -/
namespace StencilPivotPair
open Lean.Grind StencilCode StencilPivotFrame StencilQuiet ParityMachine
open StencilRelink (Buffer)
open RollCode (Tape setI)
open TensorBlocks (Table)
open FiveStore (Store eval)

variable {F : Type} [Field F] [DecidableEq F] {s : Store F} {t : Table}
  {x y z : Tape F} {N w D : Nat}

def init : List Atom := [.mov 25 2,.inc 25]
def swap : List Atom := [.mov 24 22,.mov 22 23,.mov 23 24]
def first (t : Table) := block init ;;ₜ StencilPivotPass.cmd t false
def second (t : Table) := block swap ;;ₜ StencilPivotPass.cmd t true
def cmd (t : Table) := first t ;;ₜ second t
def fee (t : Table) (N w : Nat) :=
  (2+StencilPivotPass.fee t N w)+(3+StencilPivotPass.fee t N w)

structure Left (s : Store F) (x y : Tape F) (N : Nat) : Prop
    extends Kept x y (x.ix 2+1) (x.ix 2+1+N) where
  d : y.ix 22=x.ix 22
  r : y.ix 23=x.ix 23
  target : y.ix 25=x.ix 2+1+N
  data : ∀ i, i<N → y.mem (x.ix 2+1+i)=FivePivot.left (eval s) (x.ix 22) (x.ix 23) i

structure Streams (s : Store F) (x y : Tape F) (N : Nat) : Prop
    extends Kept x y (x.ix 2+1) (x.ix 2+1+N+N) where
  left : ∀ i, i<N → y.mem (x.ix 2+1+i)=FivePivot.left (eval s) (x.ix 22) (x.ix 23) i
  right : ∀ i, i<N → y.mem (x.ix 2+1+N+i)=FivePivot.right (eval s) (x.ix 22) (x.ix 23) i

theorem buildLeft (b : Buffer t s N w D x) (room : N≤64*w*w)
    (hd : x.ix 22<N) (hr : x.ix 23<N) :
    ∃ y, Runs (first t) x y (2+StencilPivotPass.fee t N w) ∧ Left s x y N := by
  let z := after x init
  have p : Kept x z (x.ix 2+1) (x.ix 2+1) := by
    refine ⟨?_,fun _ _ _ => rfl⟩
    intro k h
    unfold Fixed at h
    simp [z,init,after,act,setI,put,show k≠25 by omega]
  have idx : z.ix 25=x.ix 2+1 := rfl
  have ll : z.ix 2<z.ix 25 := by rw [idx,p.front];omega
  obtain ⟨y,g,o⟩ := StencilPivotPass.run false (p.live b (by omega)) room ll hd hr
  have k := o.toKept
  rw [idx] at k
  refine ⟨y,(straight x init).seq g,p.trans k (by omega) (by omega),o.d,o.r,o.target,?_⟩
  intro i hi
  exact (o.data i hi).trans (StencilPivotPass.left s z i)

omit [DecidableEq F] in
theorem arrange (x : Tape F) (B : Nat) : Kept x (after x swap) B B := by
  refine ⟨?_,fun _ _ _ => rfl⟩
  intro k h
  unfold Fixed at h
  simp [swap,after,act,setI,put,show k≠22 by omega,show k≠23 by omega,show k≠24 by omega]

theorem buildRight (b : Buffer t s N w D x) (room : N≤64*w*w)
    (hd : x.ix 22<N) (hr : x.ix 23<N) (left : Left s x y N)
    (inv : x.mem (x.ix 2)=(eval s (x.ix 22) (x.ix 23))⁻¹) :
    ∃ u, Runs (second t) y u (3+StencilPivotPass.fee t N w) ∧ Streams s x u N := by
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
  obtain ⟨u,g,o⟩ := StencilPivotPass.run true (f.live b (by omega)) room
    (by rw [dest,zz];omega) (by rw [d];exact hr) (by rw [r];exact hd)
  have k := o.toKept
  rw [dest] at k
  refine ⟨u,(straight y swap).seq g,f.trans k (by omega) (by omega),?_,?_⟩
  · intro i hi
    exact (k.old _ (by omega) (.inl (by omega))).trans (left.data i hi)
  intro i hi
  rw [←dest,o.data i hi,StencilPivotPass.right s z i v,d,r]

theorem run (b : Buffer t s N w D x) (room : N≤64*w*w)
    (hd : x.ix 22<N) (hr : x.ix 23<N)
    (inv : x.mem (x.ix 2)=(eval s (x.ix 22) (x.ix 23))⁻¹) :
    ∃ y, Runs (cmd t) x y (fee t N w) ∧ Streams s x y N := by
  obtain ⟨z,g,l⟩ := buildLeft b room hd hr
  obtain ⟨y,e,h⟩ := buildRight b room hd hr l inv
  exact ⟨y,g.seq e,h⟩

#print axioms buildLeft
#print axioms buildRight
#print axioms run
end StencilPivotPair
