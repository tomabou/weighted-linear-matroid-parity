import RollDigit
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
The same cursor and proof support both directions.  The front-layout
counter T is a strict rank of completed writes; the natural-layout
counter R may rewind when the next strip is selected.
-/
namespace RollCopy
open Lean.Grind ParityMachine RollCode RollDigit

variable {F : Type} [Field F] [DecidableEq F] {x y : Tape F}
  {i j k p b q R T : Nat} {rev : Bool}

structure Source (x : Tape F) (p b q : Nat) : Prop where
  zero : x.mem 0 = 0
  low : 2 ≤ x.ix 0
  dim : x.ix 1 = x.ix 0 + span p b q
  space : x.ix 1 ≤ x.ix 2
  suffix : x.ix 3 = q

structure Saved (x : Tape F) (rev : Bool) (p b q T : Nat) (y : Tape F) : Prop where
  index : ∀ i, Free i → y.ix i = x.ix i
  zero : y.mem 0 = 0
  stable : ∀ i, 2≤i → i<x.ix 2 ∨ x.ix 2+span p b q ≤ i → y.mem i=x.mem i
  values : ∀ i, i<p → ∀ j, j<b → ∀ k, k<q → flat p q j i k < T →
    y.mem (x.ix 2+slot (!rev) p b q i j k) = x.mem (x.ix 0+slot rev p b q i j k)

structure State (x : Tape F) (rev : Bool) (p b q R T : Nat) (y : Tape F) : Prop
    extends Saved x rev p b q T y where
  mark : y.ix 4 = x.ix 0 + R
  natural : y.ix 5 = x.ix (start rev) + R
  front : y.ix 6 = x.ix (other rev) + T

omit [DecidableEq F] in
theorem cursors (h : State x rev p b q (flat b q i j k) (flat p q j i k) y) :
    y.ix (reg rev) = x.ix 0 + slot rev p b q i j k ∧
    y.ix (reg (!rev)) = x.ix 2 + slot (!rev) p b q i j k := by
  cases rev
  · exact ⟨h.natural,h.front⟩
  · exact ⟨h.front,h.natural⟩

omit [DecidableEq F] in
theorem copied {z : Tape F} (s : Source x p b q) (hi : i<p) (hj : j<b) (hk : k<q)
    (h : State x rev p b q (flat b q i j k) (flat p q j i k) y)
    (w : Sent y rev z) :
    State x rev p b q (flat b q i j (k+1)) (flat p q j i (k+1)) z := by
  have lo := s.low
  have dim := s.dim
  have space := s.space
  obtain ⟨src,dst⟩ := cursors h
  have read := slot_lt rev hi hj hk
  have write := slot_lt (!rev) hi hj hk
  refine ⟨⟨fun t ht => (w.index t ht).trans (h.index t ht),
    (w.saved 0 (by decide) (by omega)).trans h.zero,?_,?_⟩,?_,?_,?_⟩
  · intro t low high
    exact (w.saved t (by omega) (by omega)).trans (h.stable t low high)
  · intro u hu v hv a ha done
    have lt : flat p q v u a ≤ flat p q j i k := by unfold flat at *;omega
    by_cases eq : flat p q v u a = flat p q j i k
    · obtain ⟨rfl,rfl,rfl⟩ := inject hu ha hi hk eq
      rw [←dst,w.sent,src,h.stable _ (by omega) (Or.inl (by omega))]
    · have different : x.ix 2+slot (!rev) p b q u v a ≠ y.ix (reg (!rev)) := by
        intro same
        rw [dst] at same
        obtain ⟨rfl,rfl,rfl⟩ := slot_inj hu hv ha hi hj hk (Nat.add_left_cancel same)
        contradiction
      rw [w.saved _ (by omega) different]
      exact h.values u hu v hv a ha (by omega)
  · rw [w.mark,h.mark];simp only [flat,Nat.add_assoc]
  · rw [w.natural,h.natural];simp only [flat,Nat.add_assoc]
  · rw [w.front,h.front];simp only [flat,Nat.add_assoc]

theorem skip (s : Source x p b q) (h : State x rev p b q R T y) (d : Nat) :
    ∃ z, Runs (skipBy d) y z (1+(q*(d+d+1+2)+1)) ∧ State x rev p b q (R+d*q) T z := by
  obtain ⟨z,w,r⟩ := skip_ok y d q ((h.index _ (Or.inl (by decide))).trans s.suffix)
  refine ⟨z,w,⟨fun j hj => (r.index j hj).trans (h.index j hj),
    by rw [r.mem];exact h.zero,by rw [r.mem];exact h.stable,by rw [r.mem];exact h.values⟩,
    ?_,?_,r.front.trans h.front⟩
  · rw [r.mark,h.mark,Nat.mul_comm d q,Nat.add_assoc]
  · rw [r.natural,h.natural,Nat.mul_comm d q,Nat.add_assoc]

theorem copy (s : Source x p b q) (hi : i<p) (hj : j<b)
    (h : State x rev p b q (flat b q i j 0) (flat p q j i 0) y) :
    ∃ z, Runs (moveRun rev) y z (1+(q*(6+2)+1)) ∧
      State x rev p b q (flat b q i j q) (flat p q j i q) z := by
  let I (l : Nat) (z : Tape F) :=
    State x rev p b q (flat b q i j l) (flat p q j i l) z ∧ z.ix 7=l
  have init : I 0 (act y (.set 7 0)) := by
    refine ⟨⟨⟨?_,h.zero,h.stable,h.values⟩,h.mark,h.natural,h.front⟩,rfl⟩
    intro t ht
    have ne : t≠7 := by unfold Free at ht;omega
    simp only [act,setI,put,ne,if_false]
    exact h.index t ht
  have step (l : Nat) (hl : l<q) (w : Tape F) (inv : I l w) :
      w.ix 7 < w.ix 3 ∧ ∃ z, Runs (send rev) w z 6 ∧ I (l+1) z := by
    obtain ⟨r,tick⟩ := inv
    obtain ⟨z,run,g⟩ := send_ok rev r.zero
    exact ⟨by rw [tick,r.index 3 (Or.inl (by decide)),s.suffix];exact hl,
      z,run,copied s hi hj hl r g,by rw [g.tick,tick]⟩
  obtain ⟨z,run,r,_⟩ := RollLoops.iterate I init step
    (fun _ inv => by
      rw [inv.2,inv.1.index 3 (Or.inl (by decide)),s.suffix]
      exact Nat.le_refl _)
  exact ⟨z,(Runs.atom _ _).seq run,r⟩

def row (rev : Bool) (b j : Nat) :=
  (skipBy j ;;ₛ moveRun rev) ;;ₛ skipBy (b-(j+1))

def rowCost (b q : Nat) := (1+(q*(b+b+1+2)+1))+(1+(q*(6+2)+1))+(1+(q*(b+b+1+2)+1))

theorem row_ok (s : Source x p b q) (hi : i<p) (hj : j<b)
    (h : State x rev p b q (i*(b*q)) (flat p q j i 0) y) :
    ∃ z, Runs (row rev b j) y z (rowCost b q) ∧
      State x rev p b q ((i+1)*(b*q)) (flat p q j (i+1) 0) z := by
  obtain ⟨w,e,u⟩ := skip s h j
  obtain ⟨r,f,v⟩ := copy s hi hj u
  obtain ⟨z,g,l⟩ := skip s v (b-(j+1))
  have le (d : Nat) (hd : d≤b) :
      1+(q*(d+d+1+2)+1) ≤ 1+(q*(b+b+1+2)+1) := by
    have := Nat.mul_le_mul_left q (show d+d+1+2 ≤ b+b+1+2 by omega)
    omega
  refine ⟨z,((e.mono (le j (by omega))).seq f).seq (g.mono (le _ (by omega))),?_⟩
  have eq : flat b q i j q+(b-(j+1))*q = (i+1)*(b*q) := by
    have extra := Nat.mul_le_mul_right q hj
    rw [Nat.succ_mul] at extra
    rw [flat,Nat.sub_mul,Nat.succ_mul,Nat.succ_mul]
    omega
  rw [eq,show flat p q j i q = flat p q j (i+1) 0 by
    simp only [flat,Nat.succ_mul,Nat.add_zero,Nat.add_assoc]] at l
  exact l

#print axioms copied
#print axioms copy
#print axioms row_ok
end RollCopy
