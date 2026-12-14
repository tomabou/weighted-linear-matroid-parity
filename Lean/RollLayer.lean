import RollScalar
import RollCursors
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! A full tensor-mode rotation. Length a*L is implicit in the start/end
registers. The code does not mention L or any physical data address.
Output at b*t+j is the j-th local result on inputs i*L+t. -/
namespace RollLayer
open Lean.Grind ParityMachine RollCode RollLoops RollScalar RollCursors
variable {F : Type}

def sweep (a b : Nat) (c : Map) :=
  Cmd.loop (ptr (a-1)) 1 (row a b c ;;ₛ advance a)
def sweepCost (a b : Nat) (c : Map) (L : Nat) :=
  L*(rowCost a b c+a+2)+1

def layer (a b : Nat) (c : Map) :=
  (setup a ;;ₛ sweep a b c) ;;ₛ .atom (.mov 0 6) ;;ₛ .atom (.mov 1 2)
def layerCost (a b : Nat) (c : Map) (L : Nat) :=
  setupCost a L + sweepCost a b c L + (1+1)

def transform (b L : Nat) (f : (Nat → F) → Nat → F) (v : Nat → F) (k : Nat) :=
  f (fun i => v (i*L+k/b)) (k%b)

def Holds (x : Tape F) (n : Nat) (v : Nat → F) :=
  ∀ i, i < n → x.mem (x.ix 0+i) = v i

def Extra (a j : Nat) := j=3 ∨ j=4 ∨ 7+a ≤ j

variable [Field F] [DecidableEq F] {a b L t : Nat} {c : Map} {x y : Tape F}
    {f : (Nat → F) → Nat → F} {v : Nat → F}

theorem respects (h : Law a b c f) {v w : Nat → F} (same : ∀ i, i<a → v i = w i)
    {j : Nat} (hj : j<b) : f v j = f w j := by
  obtain ⟨r,left,l⟩ := h id a v v (fun _ hi => ⟨hi,rfl⟩)
  obtain ⟨s,right,r'⟩ := h id a v w (fun i hi => ⟨hi,same _ hi⟩)
  rw [left] at right
  cases right
  exact (l j hj).2.symm.trans (r' j hj).2

theorem address {i t a L : Nat} (hi : i < a) (ht : t < L) : i*L+t < a*L := by
  have h := Nat.mul_le_mul_right L hi
  rw [Nat.succ_mul] at h
  omega

structure Source (x : Tape F) (a L : Nat) (c : Map) (v : Nat → F) : Prop where
  zero : x.mem 0 = 0
  low : limit a c ≤ x.ix 0
  dim : x.ix 1 = x.ix 0 + a*L
  space : x.ix 1 ≤ x.ix 2
  input : Holds x (a*L) v

structure Progress (x : Tape F) (a b L : Nat) (c : Map) (f : (Nat → F) → Nat → F)
    (v : Nat → F) (t : Nat) (y : Tape F) : Prop where
  keep : ∀ j, j<2 ∨ Extra a j → y.ix j = x.ix j
  dest : y.ix 6 = x.ix 2
  cursor : ∀ i, i<a → y.ix (ptr i) = x.ix 0 + i*L + t
  endPtr : y.ix 2 = x.ix 2 + b*t
  zero : y.mem 0 = 0
  stable : ∀ j, limit a c ≤ j → j < x.ix 2 ∨ x.ix 2+b*t ≤ j → y.mem j = x.mem j
  done : ∀ r, r<t → ∀ j, j<b →
    y.mem (x.ix 2+b*r+j) = f (fun i => v (i*L+r)) j

omit [DecidableEq F] in
theorem begin (s : Source x a L c v) (h : Ready x a L y) :
    Progress x a b L c f v 0 y := by
  refine ⟨?_,h.dest,?_,?_,by rw [h.data,s.zero],fun _ _ _ => by rw [h.data],
    fun _ hi => by omega⟩
  · intro j hj
    exact h.fixed j (by unfold Preserve; unfold Extra at hj;omega)
  · intro i hi; exact h.read i hi
  · simpa using h.fixed 2 (Or.inl (by decide))

omit [DecidableEq F] in
theorem current (s : Source x a L c v) (h : Progress x a b L c f v t y) (ht : t<L) :
    ∀ i, i<a → input y i = v (i*L+t) := by
  intro i hi
  have pos := address hi ht
  have l := s.low
  have e := s.dim
  have d := s.space
  rw [input,h.cursor i hi,Nat.add_assoc]
  rw [h.stable _ (by omega) (Or.inl (by omega))]
  exact s.input _ pos

theorem step (law : Law a b c f) (s : Source x a L c v)
    (h : Progress x a b L c f v t y) (ht : t<L) :
    ∃ z, Runs (row a b c ;;ₛ advance a) y z (rowCost a b c+a) ∧
      Progress x a b L c f v (t+1) z := by
  have l := s.low
  have e := s.dim
  have d := s.space
  have safe (i : Nat) (hi : i<a) : 1+a ≤ y.ix (ptr i) := by
    rw [h.cursor i hi]
    unfold limit at l
    omega
  have dest : limit a c ≤ y.ix 2 := by rw [h.endPtr];omega
  obtain ⟨u,run,uok⟩ := one law h.zero safe dest
  obtain ⟨z,adv,zok⟩ := advance_ok u a
  refine ⟨z,run.seq adv,?_,?_,?_,?_,by rw [zok.data,uok.zero],?_,?_⟩
  · intro j hj
    have free : Free a j := by unfold Free;unfold Extra at hj;omega
    have ne : j ≠ 2 := by unfold Extra at hj;omega
    rw [zok.fixed j free,uok.fixed j ne,h.keep _ hj]
  · rw [zok.fixed 6 (Or.inl (by decide)),uok.fixed 6 (by decide),h.dest]
  · intro i hi
    rw [zok.value i hi,uok.fixed _ (by unfold ptr; omega),h.cursor _ hi,Nat.add_assoc]
  · rw [zok.fixed 2 (Or.inl (by decide)),uok.endPtr,h.endPtr,Nat.mul_succ,Nat.add_assoc]
  · intro j hj outside
    rw [Nat.mul_succ] at outside
    have bd := h.endPtr
    rw [zok.data,uok.same j hj (by omega),h.stable j hj (by omega)]
  · intro r hr j hj
    rw [zok.data]
    by_cases eq : r=t
    · subst r
      rw [←h.endPtr,uok.data j hj]
      exact respects law (current s h ht) hj
    · have valid : r<t := by omega
      have earlier := address valid hj
      rw [Nat.mul_comm r b,Nat.mul_comm t b] at earlier
      have bd := h.endPtr
      rw [uok.same _ (by omega) (Or.inl (by omega)),h.done r valid j hj]

omit [DecidableEq F] in
theorem test (pos : 0<a) (s : Source x a L c v) (h : Progress x a b L c f v t y) :
    (y.ix (ptr (a-1)) < y.ix 1 ↔ t<L) := by
  have last : a-1 < a := by omega
  rw [h.cursor _ last,h.keep _ (Or.inl (by decide)),s.dim]
  have total := Nat.succ_mul (a-1) L
  rw [show (a-1).succ = a by omega] at total
  omega

theorem rows (pa : 0<a) (law : Law a b c f) (s : Source x a L c v) :
    ∃ z, Runs (setup a ;;ₛ sweep a b c) x z (setupCost a L + sweepCost a b c L) ∧
      Progress x a b L c f v L z := by
  obtain ⟨u,initRun,r⟩ := ready x pa s.dim
  have start : Progress x a b L c f v 0 u := begin s r
  obtain ⟨z,run,result⟩ := iterate (i:=ptr (a-1)) (j:=1)
    (body:=row a b c ;;ₛ advance a) (n:=L) (k:=rowCost a b c+a)
    (Progress x a b L c f v) start
    (fun _ lt _ h => ⟨(test pa s h).mpr lt,step law s h lt⟩)
    (fun _ h => Nat.le_of_not_lt (fun bad => Nat.lt_irrefl _ ((test pa s h).mp bad)))
  exact ⟨z,initRun.seq run,result⟩

structure Finished (x : Tape F) (a b L : Nat) (c : Map) (f : (Nat → F) → Nat → F)
    (v : Nat → F) (y : Tape F) : Prop where
  keep : ∀ j, Extra a j → y.ix j = x.ix j
  start : y.ix 0 = x.ix 2
  endPtr : y.ix 1 = x.ix 2 + b*L
  fresh : y.ix 2 = y.ix 1
  zero : y.mem 0 = 0
  stable : ∀ j, limit a c ≤ j → j<x.ix 2 ∨ x.ix 2+b*L ≤ j → y.mem j = x.mem j
  output : Holds y (b*L) (transform b L f v)

theorem rotate (pa : 0<a) (pb : 0<b) (law : Law a b c f) (s : Source x a L c v) :
    ∃ y, Runs (layer a b c) x y (layerCost a b c L) ∧ Finished x a b L c f v y := by
  obtain ⟨z,e,h⟩ := rows pa law s
  refine ⟨_,e.seq ((Runs.atom _ (.mov 0 6)).seq (Runs.atom _ (.mov 1 2))),
    ?_,?_,?_,?_,h.zero,h.stable,?_⟩
  · intro j hj
    have z0 : j ≠ 0 := by unfold Extra at hj;omega
    have z1 : j ≠ 1 := by unfold Extra at hj;omega
    simpa only [act,setI,put,z0,z1,if_false] using h.keep j (Or.inr hj)
  · simp [act,setI,put,h.dest]
  · simp [act,setI,put,h.endPtr]
  · simp [act,setI,put]
  · intro k hk
    have lt : k/b < L := Nat.div_lt_of_lt_mul hk
    have valid := h.done _ lt _ (Nat.mod_lt k pb)
    rw [Nat.add_assoc,Nat.div_add_mod] at valid
    simpa only [act,setI,put,show (0:Nat) ≠ 1 by decide,if_true,if_false,h.dest,transform]
      using valid

#print axioms respects
#print axioms rows
#print axioms rotate
end RollLayer
