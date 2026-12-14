import RollOrder
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! One complete pair pass, including the two changes of stride. -/
namespace RollSwap
open Lean.Grind ParityMachine RollCode RollDigit RollOrder

def single (rev : Bool) (b register : Nat) :=
  .atom (.mov 3 register) ;;ₛ RollPermute.cmd rev b

def cmd (rev : Bool) (a b : Nat) :=
  if rev then single true a 9 ;;ₛ single true b 8
  else single false b 8 ;;ₛ single false a 9

def cost (a b N : Nat) :=
  (1+RollPermute.factor b*N)+(1+RollPermute.factor a*N)

variable {F : Type} [Field F] [DecidableEq F] {x y z : Tape F} {rev : Bool}
  {a b h w N p q c : Nat}

structure Vector (x : Tape F) (N : Nat) : Prop where
  zero : x.mem 0 = 0
  low : 2 ≤ x.ix 0
  dim : x.ix 1 = x.ix 0 + N
  space : x.ix 1 ≤ x.ix 2

structure Frame (x y : Tape F) (N : Nat) : Prop extends Vector y N where
  alloc : x.ix 2 ≤ y.ix 0
  high : ∀ i, 8≤i → y.ix i = x.ix i
  stable : ∀ i, 2≤i → i<x.ix 2 → y.mem i=x.mem i

omit [DecidableEq F] in
theorem Frame.trans (f : Frame x y N) (g : Frame y z N) : Frame x z N := by
  have le : x.ix 2 ≤ y.ix 2 := by have := f.alloc;have := f.dim;have := f.space;omega
  exact ⟨g.toVector,Nat.le_trans le g.alloc,fun i hi => (g.high i hi).trans (f.high i hi),
    fun i l u => (g.stable i l (Nat.lt_of_lt_of_le u le)).trans (f.stable i l u)⟩

def Moved (x y : Tape F) (rev : Bool) (p b q : Nat) :=
  ∀ i, i<p → ∀ j, j<b → ∀ k, k<q →
    y.mem (y.ix 0+slot (!rev) p b q i j k)=x.mem (x.ix 0+slot rev p b q i j k)

theorem one (rev : Bool) (pp : 0<p) (pb : 0<b) (pq : 0<q)
    (s : Vector x N) (eq : span p b q=N) (ex : x.ix c=q) :
    ∃ y, Runs (single rev b c) x y (1+RollPermute.factor b*N) ∧
      Frame x y N ∧ Moved x y rev p b q := by
  subst N
  have input : RollCopy.Source (act x (.mov 3 c)) p b q :=
    ⟨s.zero,s.low,s.dim,s.space,ex⟩
  obtain ⟨y,e,r⟩ := RollPermute.permute rev pp pb pq input
  have low : 2 ≤ x.ix 2 := by have := s.low;have := s.dim;have := s.space;omega
  have newStart : y.ix 0 = x.ix 2 := r.newStart
  refine ⟨y,(Runs.atom _ _).seq e,
    ⟨⟨r.zero,by rw [newStart];exact low,by rw [newStart];exact r.newEnd,
      Nat.le_of_eq r.fresh.symm⟩,Nat.le_of_eq newStart.symm,?_,
      fun i hi lt => r.stable i hi (Or.inl lt)⟩,r.moved⟩
  intro i hi
  rw [r.high i (Or.inr hi)]
  simp only [act,setI,put,show i≠3 by omega,if_false]

theorem forward (pa : 0<a) (pb : 0<b)
    (s : Vector x ((a*b)^(h+1+w))) (b8 : x.ix 8=b^h) (ab9 : x.ix 9=(a*b)^h) :
    ∃ y, Runs (cmd false a b) x y (cost a b ((a*b)^(h+1+w))) ∧
      Frame x y ((a*b)^(h+1+w)) ∧
      ∀ i j, y.mem (y.ix 0 + RollOrder.pack a b h (w+1) i j) =
        x.mem (x.ix 0 + RollOrder.pack a b (h+1) w i j) := by
  obtain ⟨z,e,f,c⟩ := one false (pcol pa pb h w) pb (Nat.pow_pos pb) s
    (colSpan a b h w) b8
  obtain ⟨y,g,u,r⟩ := one false (prow pa pb h w) pa (Nat.pow_pos (Nat.mul_pos pa pb))
    f.toVector (rowSpan a b h w) ((f.high 9 (by decide)).trans ab9)
  refine ⟨y,e.seq g,f.trans u,?_⟩
  intro i j
  have c' := c _ (col pa pb h w i j) _ (Nat.mod_lt (j/b^h) pb) _ (Nat.mod_lt j (Nat.pow_pos pb))
  have r' := r _ (row pa pb h w i j) _ (Nat.mod_lt (i/a^h) pa) _ (small pa pb h i j)
  simp only [slot,Bool.not_false,if_true,Bool.false_eq_true,if_false] at c' r'
  rw [middle] at c'
  rw [RollOrder.first,←RollOrder.last]
  exact r'.trans c'

theorem backward (pa : 0<a) (pb : 0<b)
    (s : Vector x ((a*b)^(h+1+w))) (b8 : x.ix 8=b^h) (ab9 : x.ix 9=(a*b)^h) :
    ∃ y, Runs (cmd true a b) x y (cost a b ((a*b)^(h+1+w))) ∧
      Frame x y ((a*b)^(h+1+w)) ∧
      ∀ i j, y.mem (y.ix 0 + RollOrder.pack a b (h+1) w i j) =
        x.mem (x.ix 0 + RollOrder.pack a b h (w+1) i j) := by
  obtain ⟨z,e,f,r⟩ := one true (prow pa pb h w) pa (Nat.pow_pos (Nat.mul_pos pa pb))
    s (rowSpan a b h w) ab9
  obtain ⟨y,g,u,c⟩ := one true (pcol pa pb h w) pb (Nat.pow_pos pb)
    f.toVector (colSpan a b h w) ((f.high 8 (by decide)).trans b8)
  rw [cost,Nat.add_comm (1+RollPermute.factor b*_)]
  refine ⟨y,e.seq g,f.trans u,?_⟩
  intro i j
  have c' := c _ (col pa pb h w i j) _ (Nat.mod_lt (j/b^h) pb) _ (Nat.mod_lt j (Nat.pow_pos pb))
  have r' := r _ (row pa pb h w i j) _ (Nat.mod_lt (i/a^h) pa) _ (small pa pb h i j)
  simp only [slot,Bool.not_true,if_true,Bool.false_eq_true,if_false] at c' r'
  rw [middle] at c'
  rw [RollOrder.first,←RollOrder.last]
  exact c'.trans r'

#print axioms one
#print axioms forward
#print axioms backward
end RollSwap
