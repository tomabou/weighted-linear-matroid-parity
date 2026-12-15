import RollRowInputs
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
From row-major rectangular arguments to a row-major product by a
single fixed program. Both direction changes are charged, including
the runtime computation of every stride used in a permutation.
-/
namespace RollRowMatrix
open Lean.Grind RollCode RollBlocks RollRowRoute TensorBlocks

def cmd (t : Table) :=
  (RollRowInputs.cmd t ;;ₛ RollMatrix.engine t) ;;ₛ
    (openLast (bank t) ;;ₛ RollLayoutCode.unpack t.d t.d)

def program (t : Table) (origin : Nat) := emit (cmd t) origin

def factor (t : Table) :=
  RollLayoutCode.factor t.d t.b + RollLayoutCode.factor t.b t.d +
    RollMatrix.factor t + RollLayoutCode.factor t.d t.d + 17

def fee (t : Table) (h : Nat) := factor t*(h+1)*(max t.r (square t))^h

variable {F : Type} [Field F] [DecidableEq F] {x y : Tape F} {t : Table}
  {h : Nat} {p : Data F}

theorem charged (t : Table) (h : Nat) :
    (RollRowInputs.cost t h + RollMatrix.price t h) +
      (2+RollLayoutCode.fee t.d t.d h) ≤ fee t h := by
  let M := max t.r (square t)
  have small : t.d*t.b ≤ M := Nat.le_trans (Nat.mul_le_mul_left t.d t.le)
    (Nat.le_max_right _ _)
  have large : t.d*t.d ≤ M := Nat.le_max_right _ _
  have step (a b : Nat) (le : a*b≤M) : RollLayoutCode.fee a b h ≤
      RollLayoutCode.factor a b * (h+1)*M^h :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)
  have one : 1≤(h+1)*M^h := Nat.mul_pos (by omega)
    (Nat.pow_pos (Nat.lt_of_lt_of_le (squarePos t) large))
  have l := step t.d t.b small
  have r := step t.b t.d (by rw [Nat.mul_comm];exact small)
  have o := step t.d t.d large
  unfold RollRowInputs.cost RollRowInputs.beforeCost RollMatrix.price fee factor
  simp only [Nat.add_mul]
  rw [Nat.mul_assoc 17]
  unfold M at *
  omega

structure Output (t : Table) (h : Nat) (p : Data F) (x y : Tape F) : Prop where
  start : x.ix 2 ≤ y.ix 0
  dim : y.ix 1=y.ix 0+(square t)^h
  space : y.ix 1≤y.ix 2
  high : ∀ i, fence t≤i → y.ix i=x.ix i
  stable : ∀ i, RollRoute.reserve t≤i → i<x.ix 2 → y.mem i=x.mem i
  read : ∀ i, i<t.d^h → ∀ j, j<t.d^h →
    y.mem (y.ix 0+i*t.d^h+j)=product (t.b^h) p (i,j)

theorem execute (ok : Valid t F) (s : RollRowInputs.Input t h p x) :
    ∃ y, Runs (cmd t) x y (fee t h) ∧ Output t h p x y := by
  obtain ⟨z,e,u,ht,v⟩ := RollRowInputs.execute s
  obtain ⟨w,f,r,eq⟩ := RollMatrix.multiply ok v (RollPad.packed t h p)
  obtain ⟨lo,hi⟩ := safe t
  obtain ⟨q,g,tg⟩ := RollRowRoute.last w lo
  have low : 2≤w.ix 0 := by
    have a := floor t
    have b := s.leftLo
    have c := s.leftDim
    have d := s.leftSpace
    have := u.alloc
    have := r.start
    omega
  have src : RollSwap.Vector q ((t.d*t.d)^h) :=
    ⟨tg.zero,by rw [tg.lo];exact low,by rw [tg.lo,tg.hi];exact r.dim,
      by rw [tg.hi,tg.free];exact r.space⟩
  have d : 0<t.d := Nat.lt_trans (by decide) t.wide
  obtain ⟨y,k,b,c,o⟩ := RollLayoutCode.backward d d src
    (tg.height.trans ((r.preserve.high _ hi).trans ht))
  refine ⟨y,((e.seq f).seq (g.seq k)).mono (charged t h),?_,c.dim,c.space,?_,?_,?_⟩
  · exact Nat.le_trans (Nat.le_trans u.alloc r.start)
      (Nat.le_trans (Nat.le_of_eq tg.lo.symm) b.monotone)
  · intro i bound
    unfold fence at bound
    exact (b.high i (by omega)).trans ((tg.high i bound).trans
      ((r.preserve.high i (by omega)).trans (u.high i bound)))
  · intro i l lt
    have l2 := Nat.le_trans (floor t) l
    have endPtr := Nat.lt_of_lt_of_le lt u.alloc
    have free := Nat.lt_of_lt_of_le endPtr r.preserve.alloc
    rw [b.stable i l2 (by rw [tg.free];exact free),tg.mem i l2,r.preserve.stable i l endPtr]
    exact u.mem i l lt
  · intro i li j lj
    rw [o i li j lj,tg.lo,tg.mem _ (by omega)]
    exact eq (i,j) (grid_mem.mpr ⟨li,lj⟩)

#print axioms charged
#print axioms execute
end RollRowMatrix
