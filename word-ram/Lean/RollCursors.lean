import RollLoops
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
From [start,end) alone compute a equispaced read cursors. For each
a steps on the probe cursor, advance input cursor i by i. All increments
and the exact test against the end pointer are present in the code.
-/
namespace RollCursors
open Lean.Grind ParityMachine RollCode RollLoops
variable {F : Type} [Field F] [DecidableEq F]

def setup (a : Nat) :=
  (init a ;;ₛ .atom (.mov 5 0) ;;ₛ .atom (.mov 6 2)) ;;ₛ
    .loop 5 1 (bump 5 a ;;ₛ scale a)

def setupCost (a L : Nat) := (a+(1+1)) + (L*(a+a*a+2)+1)
def Preserve (a i : Nat) := i < 5 ∨ 7+a ≤ i

structure Ready (s : Tape F) (a L : Nat) (x : Tape F) : Prop where
  fixed : ∀ i, Preserve a i → x.ix i = s.ix i
  data : x.mem = s.mem
  probe : x.ix 5 = s.ix 0 + a*L
  dest : x.ix 6 = s.ix 2
  read : ∀ i, i < a → x.ix (ptr i) = s.ix 0 + i*L

theorem start (s : Tape F) (a : Nat) :
    ∃ x, Runs (init a ;;ₛ .atom (.mov 5 0) ;;ₛ .atom (.mov 6 2)) s x (a+(1+1)) ∧
      Ready s a 0 x := by
  obtain ⟨t,run,h⟩ := init_ok s a
  refine ⟨_,run.seq ((Runs.atom _ (.mov 5 0)).seq (Runs.atom _ (.mov 6 2))),?_,h.data,?_,?_,?_⟩
  · intro i hi
    unfold Preserve at hi
    have p : i ≠ 5 := by omega
    have q : i ≠ 6 := by omega
    simp only [act,setI,put,p,q,if_false]
    exact h.fixed _ (by unfold Free;omega)
  · simpa [act,setI,put] using h.fixed 0 (Or.inl (by decide))
  · simpa [act,setI,put] using h.fixed 2 (Or.inl (by decide))
  · intro i hi
    have p : ptr i ≠ 5 := by unfold ptr;omega
    have q : ptr i ≠ 6 := by unfold ptr;omega
    simpa [act,setI,put,p,q] using h.value i hi

theorem step {s x : Tape F} {a t : Nat} (h : Ready s a t x) :
    ∃ y, Runs (bump 5 a ;;ₛ scale a) x y (a+a*a) ∧ Ready s a (t+1) y := by
  obtain ⟨y,run,d⟩ := scale_ok (setI x 5 (x.ix 5+a)) a
  refine ⟨y,(incs x 5 a).seq run,?_,d.data.trans h.data,?_,?_,?_⟩
  · intro i hi
    have f : Free a i := by unfold Free;unfold Preserve at hi;omega
    have ne : i ≠ 5 := by unfold Preserve at hi;omega
    rw [d.fixed i f]
    simpa only [setI,put,ne,if_false] using h.fixed i hi
  · rw [d.fixed 5 (Or.inl (by decide)),Nat.mul_succ]
    simp [setI,put,h.probe,Nat.add_assoc]
  · rw [d.fixed 6 (Or.inl (by decide))]
    exact h.dest
  · intro i hi
    have ne : ptr i ≠ 5 := by unfold ptr;omega
    rw [d.value i hi,Nat.mul_succ]
    simp [setI,put,ne,h.read i hi,Nat.add_assoc]

theorem ready (s : Tape F) {a L : Nat} (pos : 0<a) (dim : s.ix 1 = s.ix 0 + a*L) :
    ∃ x, Runs (setup a) s x (setupCost a L) ∧ Ready s a L x := by
  obtain ⟨t,a1,initInv⟩ := start s a
  have next (i : Nat) (hi : i < L) (x : Tape F) (h : Ready s a i x) :
      x.ix 5 < x.ix 1 ∧ ∃ y, Runs (bump 5 a ;;ₛ scale a) x y (a+a*a) ∧
        Ready s a (i+1) y := by
    refine ⟨?_,step h⟩
    rw [h.probe,h.fixed 1 (Or.inl (by decide)),dim]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hi pos) _
  have finish (x : Tape F) (h : Ready s a L x) : x.ix 1 ≤ x.ix 5 := by
    rw [h.fixed 1 (Or.inl (by decide)),dim,h.probe]
    exact Nat.le_refl _
  obtain ⟨x,a2,r⟩ := iterate (fun i => Ready s a i) initInv next finish
  exact ⟨x,a1.seq a2,r⟩

#print axioms ready
end RollCursors
