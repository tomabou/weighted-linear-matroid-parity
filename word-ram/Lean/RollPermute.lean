import RollCopy
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
A linear-cost reusable primitive for swapping the first two radix
digits, in either direction, with a runtime-sized suffix. Only the
middle radix b occurs in the code. No address stride is supplied.
-/
namespace RollPermute
open Lean.Grind ParityMachine RollCode RollDigit RollCopy

def strip (rev : Bool) (b j : Nat) :=
  (.atom (.mov 4 0) ;;ₛ .atom (.mov 5 (start rev))) ;;ₛ
  .loop 4 1 (row rev b j)

def stripCost (p b q : Nat) := (1+1) + (p*(rowCost b q+2)+1)

def cmd (rev : Bool) (b : Nat) :=
  (.atom (.mov 6 (other rev)) ;;ₛ RollLoops.unroll (strip rev b) b) ;;ₛ
  .atom (.mov 0 2) ;;ₛ .atom (.mov 1 (reg (!rev))) ;;ₛ .atom (.mov 2 1)

def cost (p b q : Nat) := (1+b*stripCost p b q)+(1+1+1)

def factor (b : Nat) := b+b+b+b+29

variable {F : Type} [Field F] [DecidableEq F] {x y : Tape F}
  {i j p b q : Nat} {rev : Bool}

structure Ready (x : Tape F) (rev : Bool) (p b q j : Nat) (y : Tape F) : Prop
    extends Saved x rev p b q (j*(p*q)) y where
  front : y.ix 6 = x.ix (other rev) + j*(p*q)
  done : 0<j → y.ix 5 = x.ix (start rev) + span p b q

theorem begin (rev : Bool) (s : Source x p b q) :
    ∃ y, Runs (.atom (.mov 6 (other rev))) x y 1 ∧ Ready x rev p b q 0 y := by
  refine ⟨_,Runs.atom _ _,⟨?_,s.zero,fun _ _ _ => rfl,?_⟩,?_,by omega⟩
  · intro i hi
    unfold Free at hi
    simp only [act,setI,put,show i≠6 by omega,if_false]
  · simp
  · simp [act,setI,put]

theorem restart (h : Ready x rev p b q j y) :
    ∃ z, Runs (.atom (.mov 4 0) ;;ₛ .atom (.mov 5 (start rev))) y z (1+1) ∧
      State x rev p b q (0*(b*q)) (flat p q j 0 0) z := by
  simp only [flat,Nat.zero_mul,Nat.add_zero]
  refine ⟨_,(Runs.atom _ _).seq (Runs.atom _ _),
    ⟨?_,h.zero,h.stable,h.values⟩,?_,?_,h.front⟩
  · intro i hi
    unfold Free at hi
    simp only [act,setI,put,show i≠4 by omega,show i≠5 by omega,if_false]
    exact h.index i hi
  · simp only [act,setI,put,show (4:Nat)≠5 by decide,if_true,if_false,Nat.add_zero]
    exact h.index _ (Or.inl (by decide))
  · have low : start rev < 4 := by cases rev <;> decide
    simp only [act,setI,put,show start rev≠4 by omega,if_true,if_false,Nat.add_zero]
    exact h.index _ (Or.inl low)

theorem strip_ok (pb : 0<b) (pq : 0<q) (s : Source x p b q) (hj : j<b)
    (h : Ready x rev p b q j y) :
    ∃ z, Runs (strip rev b j) y z (stripCost p b q) ∧ Ready x rev p b q (j+1) z := by
  obtain ⟨w,e,u⟩ := restart h
  let I (i : Nat) := State x rev p b q (i*(b*q)) (flat p q j i 0)
  obtain ⟨z,r,v⟩ := RollLoops.iterate (i:=4) (j:=1) (n:=p) (k:=rowCost b q)
    (body:=row rev b j) I u
    (fun i hi _ inv => ⟨by
      rw [inv.mark,inv.index 1 (Or.inl (by decide)),s.dim,span]
      exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hi (Nat.mul_pos pb pq)) _,
      row_ok s hi hj inv⟩)
    (fun _ inv => by
      rw [inv.mark,inv.index 1 (Or.inl (by decide)),s.dim,span]
      exact Nat.le_refl _)
  unfold I at v
  rw [show flat p q j p 0 = (j+1)*(p*q) by simp only [flat,Nat.add_zero,Nat.succ_mul]] at v
  exact ⟨z,e.seq r,v.toSaved,v.front,fun _ => v.natural⟩

structure Result (x : Tape F) (rev : Bool) (p b q : Nat) (y : Tape F) : Prop where
  newStart : y.ix 0 = x.ix 2
  newEnd : y.ix 1 = x.ix 2 + span p b q
  fresh : y.ix 2 = y.ix 1
  high : ∀ i, i=3 ∨ 8≤i → y.ix i = x.ix i
  zero : y.mem 0 = 0
  stable : ∀ i, 2≤i → i<x.ix 2 ∨ x.ix 2+span p b q ≤ i → y.mem i=x.mem i
  moved : ∀ i, i<p → ∀ j, j<b → ∀ k, k<q →
    y.mem (y.ix 0+slot (!rev) p b q i j k) = x.mem (x.ix 0+slot rev p b q i j k)

theorem execute (rev : Bool) (pb : 0<b) (pq : 0<q) (s : Source x p b q) :
    ∃ y, Runs (cmd rev b) x y (cost p b q) ∧ Result x rev p b q y := by
  obtain ⟨w,e,u⟩ := begin rev s
  obtain ⟨z,f,v⟩ := RollLoops.each (f:=strip rev b) (k:=stripCost p b q) (n:=b)
    (Ready x rev p b q) u (fun _ hj _ h => strip_ok pb pq s hj h)
  have endPtr : z.ix (reg (!rev)) = x.ix 2 + span p b q := by
    cases rev
    · rw [span,Nat.mul_left_comm];exact v.front
    · exact v.done pb
  have final := v.index 2 (Or.inl (by decide))
  have high : 2 < reg (!rev) := by cases rev <;> decide
  refine ⟨_,(e.seq f).seq ((Runs.atom _ (.mov 0 2)).seq
    ((Runs.atom _ (.mov 1 (reg (!rev)))).seq (Runs.atom _ (.mov 2 1)))),
    final,?_,rfl,?_,v.zero,v.stable,?_⟩
  · simp only [act,setI,put,show (1:Nat)≠2 by decide,show reg (!rev) ≠ 0 by omega,if_false,
      if_true,endPtr]
  · intro i hi
    simp only [act,setI,put,show i≠0 by omega,show i≠1 by omega,show i≠2 by omega,if_false]
    exact v.index _ (by unfold Free;omega)
  · intro i hi j hj k hk
    simp only [act,setI,put,show (0:Nat) ≠ 2 by decide,show (0:Nat) ≠ 1 by decide,
      if_false,if_true,final]
    exact v.values i hi j hj k hk (index_lt hj hi hk)

theorem charged (pp : 0<p) (pb : 0<b) (pq : 0<q) :
    cost p b q ≤ factor b * span p b q := by
  let c := (b+b+b+b+22)
  have a : rowCost b q+2 ≤ q*c := by
    unfold rowCost c
    simp only [Nat.mul_add,Nat.mul_one]
    omega
  have u := Nat.mul_le_mul_left p a
  have pos := Nat.mul_pos pp pq
  have v : stripCost p b q ≤ p*q*(c+3) := by
    rw [Nat.mul_add,Nat.mul_assoc p q c]
    unfold stripCost
    omega
  have w := Nat.mul_le_mul_left b v
  have value : b*(p*q) = span p b q := Nat.mul_left_comm _ _ _
  rw [←Nat.mul_assoc,value,Nat.mul_add] at w
  have room : 0<span p b q := Nat.mul_pos pp (Nat.mul_pos pb pq)
  have eq : factor b = c+7 := by unfold c factor;omega
  rw [eq,Nat.mul_comm,Nat.mul_add]
  unfold cost
  omega

theorem permute (rev : Bool) (pp : 0<p) (pb : 0<b) (pq : 0<q) (s : Source x p b q) :
    ∃ y, Runs (cmd rev b) x y (factor b*span p b q) ∧ Result x rev p b q y := by
  obtain ⟨y,e,r⟩ := execute rev pb pq s
  exact ⟨y,e.mono (charged pp pb pq),r⟩

#print axioms execute
#print axioms charged
#print axioms permute
end RollPermute
