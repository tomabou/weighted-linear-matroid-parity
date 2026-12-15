import RollCode
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Generic finite unrolling and dynamic while loops, costed in actual
instructions. The cursor bank is exclusively index registers 7..7+a-1.
No field tape cell is used as a free index. -/
namespace RollLoops
open Lean.Grind ParityMachine RollCode
variable {F : Type} [Field F] [DecidableEq F]

def unroll (f : Nat → Cmd) : Nat → Cmd
  | 0 => .skip
  | n+1 => unroll f n ;;ₛ f n

theorem each {s : Tape F} {n k : Nat} {f : Nat → Cmd}
    (I : Nat → Tape F → Prop) (start : I 0 s)
    (step : ∀ i, i < n → ∀ x, I i x → ∃ y, Runs (f i) x y k ∧ I (i+1) y) :
    ∃ t, Runs (unroll f n) s t (n*k) ∧ I n t := by
  induction n with
  | zero => exact ⟨s,⟨_,.skip s,Nat.zero_le _⟩,start⟩
  | succ n ih =>
    obtain ⟨x,e,h⟩ := ih (fun i hi => step i (by omega))
    obtain ⟨y,z,t⟩ := step n (by omega) x h
    rw [Nat.succ_mul]
    exact ⟨y,e.seq z,t⟩

theorem iterate {s : Tape F} {n k i j : Nat} {body : Cmd}
    (I : Nat → Tape F → Prop) (start : I 0 s)
    (step : ∀ a, a < n → ∀ x, I a x →
      x.ix i < x.ix j ∧ ∃ y, Runs body x y k ∧ I (a+1) y)
    (stop : ∀ x, I n x → x.ix j ≤ x.ix i) :
    ∃ t, Runs (.loop i j body) s t (n*(k+2)+1) ∧ I n t := by
  suffices aux : ∀ r a, a+r=n → ∀ x, I a x →
      ∃ t, Runs (.loop i j body) x t (r*(k+2)+1) ∧ I n t from
    aux n 0 (by omega) s start
  intro r
  induction r with
  | zero =>
    intro a eq x h
    rw [Nat.add_zero] at eq
    subst a
    exact ⟨x,⟨_,.stop (stop x h),by simp⟩,h⟩
  | succ r ih =>
    intro a eq x h
    obtain ⟨go,y,⟨m,e,em⟩,hy⟩ := step a (by omega) x h
    obtain ⟨z,⟨l,p,pl⟩,hz⟩ := ih (a+1) (by omega) y hy
    exact ⟨z,⟨_,.again go e p,by rw [Nat.succ_mul];omega⟩,hz⟩

def bump (d : Nat) (k : Nat) := unroll (fun _ => .atom (.inc d)) k

omit [Field F] [DecidableEq F] in
theorem base (x : Tape F) (d : Nat) : setI x d (x.ix d) = x := by
  have e : put x.ix d (x.ix d) = x.ix := by
    funext j
    by_cases h : j=d <;> simp [put,h]
  simp [setI,e]

omit [Field F] [DecidableEq F] in
theorem again (x : Tape F) (d a b : Nat) : setI (setI x d a) d b = setI x d b := by
  have e : put (put x.ix d a) d b = put x.ix d b := by
    funext j
    by_cases h : j=d <;> simp [put,h]
  simp [setI,e]

theorem incs (s : Tape F) (d k : Nat) : Runs (bump d k) s (setI s d (s.ix d+k)) k := by
  induction k with
  | zero =>
    rw [Nat.add_zero,base]
    exact ⟨0,.skip _,Nat.le_refl _⟩
  | succ k ih =>
    have step := ih.seq (Runs.atom _ (.inc d))
    simpa only [bump,unroll,act,show (setI s d (s.ix d+k)).ix d = s.ix d+k by simp [setI,put],
      again,Nat.add_assoc] using step

def ptr (i : Nat) := 7+i
def Free (a i : Nat) := i < 7 ∨ 7+a ≤ i

structure Bank (s : Tape F) (a : Nat) (v : Nat → Nat) (x : Tape F) : Prop where
  fixed : ∀ i, Free a i → x.ix i = s.ix i
  data : x.mem = s.mem
  value : ∀ i, i < a → x.ix (ptr i) = v i

theorem bank {s : Tape F} {n k : Nat} {f : Nat → Cmd} (v : Nat → Nat)
    (step : ∀ i, i < n → ∀ x : Tape F, x.ix 0=s.ix 0 → x.ix (ptr i)=s.ix (ptr i) →
      Runs (f i) x (setI x (ptr i) (v i)) k) :
    ∃ y, Runs (unroll f n) s y (n*k) ∧ Bank s n v y := by
  apply each (fun i x => Bank s i v x)
  · exact ⟨fun _ _ => rfl,rfl,fun i hi => by omega⟩
  intro i hi x h
  have z := h.fixed 0 (Or.inl (by decide))
  have old := h.fixed (ptr i) (Or.inr (Nat.le_refl _))
  refine ⟨_,step i hi x z old,?_,rfl.trans h.data,?_⟩
  · intro j free
    have ne : j ≠ ptr i := by unfold ptr;unfold Free at free;omega
    simp only [setI,put,ne,if_false]
    exact h.fixed j (by unfold Free at *; omega)
  · intro j hj
    by_cases e : j=i
    · subst j; simp [setI,put]
    have ne : ptr j ≠ ptr i := by unfold ptr; omega
    simp only [setI,put,ne,if_false]
    exact h.value _ (by omega)

def init (a : Nat) := unroll (fun i => .atom (.mov (ptr i) 0)) a
def scale (a : Nat) := unroll (fun i => bump (ptr i) i) a
def advance (a : Nat) := unroll (fun i => .atom (.inc (ptr i))) a

theorem init_ok (s : Tape F) (a : Nat) :
    ∃ y, Runs (init a) s y a ∧ Bank s a (fun _ => s.ix 0) y := by
  rw [show Runs (init a) s = Runs (unroll (fun i => .atom (.mov (ptr i) 0)) a) s from rfl]
  have h := bank (s:=s) (n:=a) (k:=1) (f:=fun i => .atom (.mov (ptr i) 0))
    (fun _ => s.ix 0) (by
      intro i _ x e _
      simpa only [act,e] using Runs.atom x (.mov (ptr i) 0))
  simpa only [Nat.mul_one] using h

theorem scale_ok (s : Tape F) (a : Nat) :
    ∃ y, Runs (scale a) s y (a*a) ∧ Bank s a (fun i => s.ix (ptr i)+i) y := by
  apply bank
  intro i hi x _ e
  simpa only [e] using (incs x (ptr i) i).mono (Nat.le_of_lt hi)

theorem advance_ok (s : Tape F) (a : Nat) :
    ∃ y, Runs (advance a) s y a ∧ Bank s a (fun i => s.ix (ptr i)+1) y := by
  have h := bank (s:=s) (n:=a) (k:=1) (f:=fun i => .atom (.inc (ptr i)))
    (fun i => s.ix (ptr i)+1) (by
      intro i _ x _ e
      simpa only [act,e] using Runs.atom x (.inc (ptr i)))
  simpa only [Nat.mul_one,advance] using h

#print axioms each
#print axioms iterate
#print axioms bank
#print axioms scale_ok
#print axioms advance_ok
end RollLoops
