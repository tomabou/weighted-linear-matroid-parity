import StencilRankSeek

/-!
One simultaneous update of the two compact rank arrays. Source
pointers may point either below the first matrix or past the second;
their ranges can overlap one another. Neither may intersect a bank
being modified, nor the two scalar scratch registers.
-/
namespace StencilRankWrite
open Lean.Grind ParityMachine RollCode StencilRankSeek
open FiveStore (Vec)

def cell :=
  .atom (.load 1 12) ;;ₛ .atom (.store 10 1) ;;ₛ
    .atom (.load 1 13) ;;ₛ .atom (.store 11 1)
def bump :=
  .atom (.inc 11) ;;ₛ .atom (.inc 12) ;;ₛ .atom (.inc 13) ;;ₛ .atom (.inc 14)
def body := (cell ;;ₛ bump) ;;ₛ RollTally.tally 10 5 1
def rowFee (w : Nat) := (4+4)+(w*(1+3)+2)

variable {F : Type} [Field F] [DecidableEq F] {x y z : Tape F} {u v : Vec F}
  {N w k i : Nat}

def Outside (x : Tape F) (N w l : Nat) :=
  2≤l ∧ (l<x.ix 0 ∨ x.ix 3+w*N≤l)

structure Arguments (x : Tape F) (u v : Vec F) (N w : Nat) : Prop where
  left : ∀ i, i<N → Outside x N w (x.ix 7+i) ∧ x.mem (x.ix 7+i)=u i
  right : ∀ i, i<N → Outside x N w (x.ix 8+i) ∧ x.mem (x.ix 8+i)=v i

structure Safe (x : Tape F) (u v : Vec F) (N w k : Nat) : Prop extends Arguments x u v N w where
  dim : x.ix 1=N
  width : x.ix 5=w
  used : x.ix 9=k
  space : k<w
  low : 2≤x.ix 0
  apart : x.ix 0+N*w≤x.ix 3

structure Written (x y : Tape F) : Prop where
  index : y.ix=x.ix
  zero : y.mem 0=0
  left : y.mem (x.ix 10)=x.mem (x.ix 12)
  right : y.mem (x.ix 11)=x.mem (x.ix 13)
  old : ∀ l, 2≤l → l≠x.ix 10 → l≠x.ix 11 → y.mem l=x.mem l

theorem write (zero : x.mem 0=0) (lo : 2≤x.ix 10) (apart : x.ix 10<x.ix 11)
    (safe : 2≤x.ix 13) (free : x.ix 13≠x.ix 10) :
    ∃ y, Runs cell x y 4 ∧ Written x y := by
  refine ⟨_,(Runs.atom _ (.load 1 12)).seq ((Runs.atom _ (.store 10 1)).seq
    ((Runs.atom _ (.load 1 13)).seq (Runs.atom _ (.store 11 1)))),rfl,?_,?_,?_,?_⟩
  all_goals
    simp only [act,setF,put,ite_true]
    intros
    grind

structure State (x y : Tape F) (u v : Vec F) (N w k i : Nat) : Prop where
  fixed : ∀ l, Free l → y.ix l=x.ix l
  zero : y.mem 0=0
  old : ∀ l, Outside x N w l → y.mem l=x.mem l
  dstU : y.ix 10=x.ix 0+i*w+k
  dstV : y.ix 11=x.ix 3+k*N+i
  srcU : y.ix 12=x.ix 7+i
  srcV : y.ix 13=x.ix 8+i
  count : y.ix 14=i
  left : ∀ a, a<N → ∀ j, j<w → y.mem (x.ix 0+a*w+j)=
    if j=k ∧ a<i then u a else x.mem (x.ix 0+a*w+j)
  right : ∀ j, j<w → ∀ a, a<N → y.mem (x.ix 3+j*N+a)=
    if j=k ∧ a<i then v a else x.mem (x.ix 3+j*N+a)

omit [DecidableEq F] in
theorem start (s : Safe x u v N w k) (p : Positioned x y N k) : State x y u v N w k 0 := by
  have := s.low
  have := s.apart
  refine ⟨p.fixed,p.zero,fun _ h => p.mem _ h.1,by rw [p.u,Nat.zero_mul,Nat.add_zero],
    p.v,p.a,p.b,p.count,?_,?_⟩
  · intro a _ j _
    rw [ite_eq_right (by omega)];exact p.mem _ (by omega)
  · intro j _ a _
    rw [ite_eq_right (by omega)];exact p.mem _ (by omega)

theorem walk (w : Nat) (eq : x.ix 5=w) :
    ∃ y, Runs (bump ;;ₛ RollTally.tally 10 5 1) x y (4+(w*(1+3)+2)) ∧
      y.mem=x.mem ∧ (∀ l, Free l → y.ix l=x.ix l) ∧ y.ix 10=x.ix 10+w ∧
      y.ix 11=x.ix 11+1 ∧ y.ix 12=x.ix 12+1 ∧ y.ix 13=x.ix 13+1 ∧ y.ix 14=x.ix 14+1 := by
  let z := act (act (act (act x (.inc 11)) (.inc 12)) (.inc 13)) (.inc 14)
  have e : Runs bump x z 4 := (Runs.atom _ _).seq ((Runs.atom _ _).seq
    ((Runs.atom _ _).seq (Runs.atom _ _)))
  obtain ⟨y,g,m⟩ := RollTally.run z (by decide : 10≠4) (by decide : 5≠4) (by decide) 1
  rw [show z.ix 5=w from eq] at g m
  refine ⟨y,e.seq g,m.mem,?_,by rw [m.acc,Nat.mul_one];rfl,
    m.fixed _ (by decide) (by decide),m.fixed _ (by decide) (by decide),
    m.fixed _ (by decide) (by decide),m.fixed _ (by decide) (by decide)⟩
  intro l h
  unfold Free at h
  rw [m.fixed _ (by omega) (by omega)]
  simp only [z,act,setI,put,show l≠14 by omega,show l≠13 by omega,
    show l≠12 by omega,show l≠11 by omega,ite_false]

omit [DecidableEq F] in
theorem target (s : Safe x u v N w k) (hi : i<N) (p : State x y u v N w k i) :
    2≤y.ix 10 ∧ y.ix 10<x.ix 3 ∧ x.ix 3≤y.ix 11 ∧ y.ix 11<x.ix 3+w*N := by
  have a := RollLayer.address hi s.space
  have b := RollLayer.address s.space hi
  have := s.low
  have := s.apart
  rw [p.dstU,p.dstV]
  omega

omit [DecidableEq F] in
theorem values (s : Safe x u v N w k) (hi : i<N) (p : State x y u v N w k i)
    (g : Written y z) :
    (∀ l, Outside x N w l → z.mem l=x.mem l) ∧
    (∀ a, a<N → ∀ j, j<w → z.mem (x.ix 0+a*w+j)=
      if j=k ∧ a<i+1 then u a else x.mem (x.ix 0+a*w+j)) ∧
    (∀ j, j<w → ∀ a, a<N → z.mem (x.ix 3+j*N+a)=
      if j=k ∧ a<i+1 then v a else x.mem (x.ix 3+j*N+a)) := by
  obtain ⟨low,below,above,bound⟩ := target s hi p
  have apart := s.apart
  have s0 := s.low
  have tu := p.dstU
  have tv := p.dstV
  refine ⟨?_,?_,?_⟩
  · intro l h
    have := h.2
    exact (g.old l h.1 (by omega) (by omega)).trans (p.old _ h)
  · intro a ha j hj
    by_cases equal : a=i ∧ j=k
    · obtain ⟨rfl,rfl⟩ := equal
      rw [ite_eq_left (by omega),←tu,g.left,p.srcU,p.old _ (s.left _ hi).1,(s.left _ hi).2]
    have diff : x.ix 0+a*w+j≠y.ix 10 := by
      rw [tu,Nat.add_assoc,Nat.add_assoc]
      exact fun h => equal (RollDigit.split hj s.space (Nat.add_left_cancel h))
    have h := RollLayer.address ha hj
    rw [g.old _ (by omega) diff (by omega),p.left _ ha _ hj]
    by_cases old : j=k ∧ a<i
    · rw [ite_eq_left old,ite_eq_left (by omega)]
    · rw [ite_eq_right old,ite_eq_right (by omega)]
  · intro j hj a ha
    by_cases equal : j=k ∧ a=i
    · obtain ⟨rfl,rfl⟩ := equal
      rw [ite_eq_left (by omega),←tv,g.right,p.srcV,p.old _ (s.right _ hi).1,(s.right _ hi).2]
    have diff : x.ix 3+j*N+a≠y.ix 11 := by
      rw [tv,Nat.add_assoc,Nat.add_assoc]
      exact fun h => equal (RollDigit.split ha hi (Nat.add_left_cancel h))
    rw [g.old _ (by omega) (by omega) diff,p.right _ hj _ ha]
    by_cases old : j=k ∧ a<i
    · rw [ite_eq_left old,ite_eq_left (by omega)]
    · rw [ite_eq_right old,ite_eq_right (by omega)]

#print axioms write
#print axioms values
end StencilRankWrite
