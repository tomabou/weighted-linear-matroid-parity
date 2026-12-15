import RollExpand
import RollDepth
import RollStride
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Compute D=d^h and B=b^h at the least h covering a supplied N.
Each logical dimension and pointer is read once from ordinary registers.
The scratch bank is 0..17, independent of all dimensions. -/
namespace RollExpandHead
open Lean.Grind RollCode ParityMachine TensorBlocks RollBlocks FiveBoundTensor

def save :=
  .atom (.mov 10 2) ;;ₛ .atom (.mov 11 3) ;;ₛ .atom (.mov 12 5) ;;ₛ
    .atom (.mov 13 6) ;;ₛ .atom (.mov 14 4)

def route := .atom (.mov 2 10) ;;ₛ .atom (.mov 8 6) ;;ₛ .atom (.mov 6 14) ;;ₛ .atom (.mov 7 12)

def cmd (t : Table) :=
  ((save ;;ₛ RollDepth.powers t) ;;ₛ RollStride.raise 15 3 9 t.b) ;;ₛ route

def factor (t : Table) := (t.d+area t+20)+(t.b+10)+9
def fee (t : Table) (h : Nat) := factor t*(h+1)*(area t)^h

variable {F : Type} [Field F] [DecidableEq F] {x y : Tape F} {t : Table} {h : Nat}

structure Saved (x y : Tape F) : Prop where
  left : y.ix 0=x.ix 0
  dim : y.ix 1=x.ix 1
  alloc : y.ix 2=x.ix 2
  dest : y.ix 10=x.ix 2
  right : y.ix 11=x.ix 3
  inner : y.ix 12=x.ix 5
  cols : y.ix 13=x.ix 6
  rows : y.ix 14=x.ix 4
  mem : y.mem=x.mem
  high : ∀ i, 15≤i → y.ix i=x.ix i

theorem saving (x : Tape F) :
    ∃ y, Runs save x y 5 ∧ Saved x y := by
  refine ⟨_,(Runs.atom _ (.mov 10 2)).seq ((Runs.atom _ (.mov 11 3)).seq
    ((Runs.atom _ (.mov 12 5)).seq ((Runs.atom _ (.mov 13 6)).seq
      (Runs.atom _ (.mov 14 4))))),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro i hi
  simp only [act,setI,put]
  grind

structure Ready (t : Table) (h : Nat) (x y : Tape F) : Prop where
  left : y.ix 0=x.ix 0
  alloc : y.ix 2=x.ix 2
  height : y.ix 3=h
  rows : y.ix 6=x.ix 4
  inner : y.ix 7=x.ix 5
  wide : y.ix 8=t.d^h
  thin : y.ix 9=t.b^h
  dest : y.ix 10=x.ix 2
  right : y.ix 11=x.ix 3
  inner2 : y.ix 12=x.ix 5
  cols : y.ix 13=x.ix 6
  mem : y.mem=x.mem
  high : ∀ i, 18≤i → y.ix i=x.ix i

theorem estimate (t : Table) (h : Nat) :
    ((5+(3+(h*(RollDepth.per t h+2)+1)))+(t.b+10)*(h+1)*t.b^h)+4 ≤ fee t h := by
  have cost := RollDepth.estimate t h
  have large : t.b ≤ area t := Nat.le_mul_of_pos_left _ (by have := t.wide;omega)
  have thin := Nat.mul_le_mul_left ((t.b+10)*(h+1)) (Nat.pow_le_pow_left large h)
  have one : 0 < (h+1)*(area t)^h := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (areaPos t))
  unfold fee factor
  rw [Nat.add_mul (t.d+area t+20+(t.b+10)) 9,Nat.add_mul (t.d+area t+20) (t.b+10),Nat.add_mul _ (9*_),
    Nat.add_mul _ ((t.b+10)*_),Nat.mul_assoc 9]
  omega

theorem run (t : Table) (x : Tape F) :
    let h := depth t.d (x.ix 1)
    ∃ y, Runs (cmd t) x y (fee t h) ∧ Ready t h x y := by
  intro H
  obtain ⟨w,e,a⟩ := saving x
  obtain ⟨z,g,p⟩ := RollDepth.compute t w
  rw [a.dim] at p g
  obtain ⟨u,f,q⟩ := RollStride.power z (by decide : 3<15) (by decide : 9<15)
    (by decide) t.thin
  rw [p.level] at q f
  let y := act (act (act (act u (.mov 2 10)) (.mov 8 6)) (.mov 6 14)) (.mov 7 12)
  have moves : Runs route u y 4 := (Runs.atom _ _).seq ((Runs.atom _ _).seq ((Runs.atom _ _).seq (Runs.atom _ _)))
  have same (j : Nat) (lo : 8≤j) (ne : j≠9) (keep : j<15 ∨ 18≤j) :
      u.ix j=w.ix j := (q.fixed j ne keep).trans (p.high j lo)
  have stable (j : Nat) (hj : 9≤j) : y.ix j=u.ix j := by
    simp only [y,act,setI,put]
    grind
  refine ⟨y,(((e.seq g).seq f).seq moves).mono (estimate t H),
    (q.fixed 0 (by decide) (by decide)).trans (p.start.trans a.left),?_,
    (q.fixed 3 (by decide) (by decide)).trans p.level,
    (same 14 (by decide) (by decide) (by decide)).trans a.rows,
    (same 12 (by decide) (by decide) (by decide)).trans a.inner,
    (q.fixed 6 (by decide) (by decide)).trans p.rows,
    (stable 9 (by decide)).trans q.value,?_,?_,?_,?_,q.mem.trans (p.memory.trans a.mem),?_⟩
  · exact (same 10 (by decide) (by decide) (by decide)).trans a.dest
  · exact (stable _ (by decide)).trans ((same _ (by decide) (by decide) (by decide)).trans a.dest)
  · exact (stable _ (by decide)).trans ((same _ (by decide) (by decide) (by decide)).trans a.right)
  · exact (stable _ (by decide)).trans ((same _ (by decide) (by decide) (by decide)).trans a.inner)
  · exact (stable _ (by decide)).trans ((same _ (by decide) (by decide) (by decide)).trans a.cols)
  intro i hi
  exact (stable _ (by omega)).trans ((same i (by omega) (by omega) (by omega)).trans
    (a.high i (by omega)))

#print axioms saving
#print axioms estimate
#print axioms run
end RollExpandHead
