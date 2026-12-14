import RollBand
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Compact row-major to zero-extended row-major, charged at 18
instructions per padded entry. No initial zero register is assumed.
0: source, 2: destination, 6/7: logical shape, 8/9: physical shape. -/
namespace RollExpand
open Lean.Grind ParityMachine RollCode RollBand

def cmd := ((.atom .zero ;;ₛ .atom (.set 4 0)) ;;ₛ .loop 4 6 row) ;;ₛ
    (.atom (.set 7 0) ;;ₛ .loop 4 8 row)

variable {F : Type} [Field F] [DecidableEq F] {x y : Tape F}

structure Input (x : Tape F) : Prop where
  source : 2≤x.ix 0
  space : x.ix 0+x.ix 6*x.ix 7 ≤ x.ix 2
  rows : x.ix 6≤x.ix 8
  cols : x.ix 7≤x.ix 9
  positive : 0<x.ix 8 ∧ 0<x.ix 9

structure Result (x y : Tape F) : Prop where
  dest : y.ix 2 = x.ix 2+x.ix 8*x.ix 9
  fixed : ∀ j, free j → j≠7 → y.ix j = x.ix j
  zero : y.mem 0 = 0
  stable : ∀ j, 2≤j → j<x.ix 2 → y.mem j = x.mem j
  data : ∀ i, i<x.ix 8 → ∀ j, j<x.ix 9 → y.mem (x.ix 2+i*x.ix 9+j) =
    if i<x.ix 6 ∧ j<x.ix 7 then x.mem (x.ix 0+i*x.ix 7+j) else 0

theorem charge {m M N : Nat} (hm : m≤M) (p : 0<M) (r : 0<N) :
    (2+(m*(N*7+6)+1))+(1+((M-m)*(N*7+6)+1)) ≤ 18*(M*N) := by
  have bound : m*(N*7+6)+(M-m)*(N*7+6) = M*N*7+M*6 := by
    rw [←Nat.add_mul,Nat.add_sub_of_le hm,Nat.mul_add,Nat.mul_assoc]
  have := Nat.le_mul_of_pos_right M r
  omega

theorem run (s : Input x) :
    ∃ y, Runs cmd x y (18*(x.ix 8*x.ix 9)) ∧ Result x y := by
  have lo := s.source
  have safe := s.space
  have large := s.rows
  let a := act (act x .zero) (.set 4 0)
  have zero : a.mem 0=0 := by simp [a,act,setF,setI,put];grind
  have mem (j : Nat) (lo : 2≤j) : a.mem j=x.mem j := by
    simp [a,act,setF,setI,put,show j≠0 by omega]
  have index (j : Nat) (ne : j≠4) : a.ix j=x.ix j := by
    simp [a,act,setF,setI,put,ne]
  obtain ⟨z,g,p⟩ := RollBand.run (n:=x.ix 6) (stop:=6) zero lo safe s.cols
    (by unfold free;omega) (by change x.ix 6 = 0+x.ix 6;omega)
  let w := act z (.set 7 0)
  have dim : w.ix 4=x.ix 6 := by
    change z.ix 4=x.ix 6
    rw [p.count]
    change 0+x.ix 6=x.ix 6
    omega
  have src : w.ix 0=x.ix 0+x.ix 6*x.ix 7 := p.src
  have dest : w.ix 2=x.ix 2+x.ix 6*x.ix 9 := p.dest
  have keep (j : Nat) (hj : free j) (ne : j ≠ 7) : w.ix j=x.ix j := by
    simp only [w,act,setI,put,ne,if_false,p.fixed j hj,index j hj.2.2.1]
  have rows := keep 8 (by unfold free;omega) (by decide)
  have cols := keep 9 (by unfold free;omega) (by decide)
  have width : w.ix 7=0 := by simp [w,act,setI,put]
  obtain ⟨y,f,q⟩ := RollBand.run (x:=w) (n:=x.ix 8-x.ix 6) (stop:=8) p.zero
    (by omega) (by rw [width,Nat.mul_zero];omega) (by omega)
    (by unfold free;omega) (by omega)
  rw [cols] at f
  have stable (j : Nat) (low : 2≤j) (hi : j<x.ix 2) : y.mem j=x.mem j :=
    (q.stable j low (by omega)).trans ((p.stable j low hi).trans (mem j low))
  have header : Runs (.atom .zero ;;ₛ .atom (.set 4 0)) x a 2 :=
    (Runs.atom _ _).seq (Runs.atom _ _)
  have changeWidth : Runs (.atom (.set 7 0)) z w 1 := Runs.atom _ _
  refine ⟨y,((header.seq g).seq (changeWidth.seq f)).mono
    (charge large s.positive.1 s.positive.2),?_,
    fun j hj ne => (q.fixed j hj).trans (keep j hj ne),q.zero,stable,?_⟩
  · rw [q.dest,dest,cols,Nat.add_assoc,←Nat.add_mul,Nat.add_sub_of_le large]
  intro i hi j hj
  by_cases inside : i<x.ix 6
  · have slot := RollLayer.address inside hj
    rw [q.stable _ (by omega) (by omega)]
    change z.mem (x.ix 2+i*x.ix 9+j) = _
    have v := p.data i inside j hj
    rw [index 2 (by decide),index 9 (by decide),index 7 (by decide),index 0 (by decide),
      mem _ (by omega)] at v
    simpa [inside] using v
  have shift : x.ix 2+i*x.ix 9+j = w.ix 2+(i-x.ix 6)*w.ix 9+j := by
    rw [dest,cols,Nat.add_assoc (x.ix 2) (x.ix 6*x.ix 9),←Nat.add_mul,Nat.add_sub_of_le (by omega)]
  rw [shift,q.data _ (by omega) _ (by omega),width]
  simp [inside]

#print axioms charge
#print axioms run
end RollExpand
