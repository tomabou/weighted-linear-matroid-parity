import TensorUniform

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Prime-field asymptotic rank input -> a dimension-indexed ParityCode
subprogram for every field.  The external hypothesis uses integer
coefficient comparison: p=0 means equality after clearing one common
denominator; positive p means equality modulo p of integer coefficients.
No algorithm, execution trace or time recurrence is assumed.

This is an arithmetic subprogram family. It is not a proof that a single
fixed list of instructions generates or interprets those subprograms for
every dimension, nor a proof of the external rank theorem.
-/
namespace TensorAVZ
open Lean.Grind TensorTape TensorBlocks TensorKernel TensorCertificate TensorTotal
  TensorUniform FiveBoundTensor ParityCode ParityRectRun

inductive Shape where
  | rect
  | square

def side : Shape → Nat → Nat
  | .rect => fun s => s^2
  | .square => id

def middle : Shape → Nat → Nat
  | .rect => FiveBound.width
  | .square => id

/-- Only cofinal block sizes are required, at exponent (2e-1)/(2q).
For the requested q,e these are 2+1/(4k), 9/4+3/(8k).
The implicit constant may depend on p and the requested precision. -/
def RankInput (sh : Shape) (q e : Nat) : Prop :=
  ∀ p : Nat, p = 0 ∨ Prime p → ∃ C : Nat, ∀ B : Nat,
    ∃ t : Table, t.d = side sh t.b ∧ B ≤ t.d ∧ 0 < t.L ∧ (0 < p → t.L = 1) ∧
      Certificate t p ∧ t.r^(q*2) ≤ C*t.d^(2*e-1)

def External (k : Nat) : Prop :=
  RankInput .rect (2*k) (4*k+1) ∧ RankInput .square (4*k) (9*k+2)

variable {sh : Shape} {q e p k : Nat} {w : Nat → Nat}

theorem absorb {C D R : Nat} (he : 0 < e) (h : C ≤ D)
    (bound : R^(q*2) ≤ C*D^(2*e-1)) : R^q ≤ D^e := by
  have lim := Nat.le_trans bound (Nat.mul_le_mul_right _ h)
  rw [Nat.pow_mul,←Nat.pow_succ',show (2*e-1).succ=2*e by omega,Nat.mul_comm 2 e,Nat.pow_mul] at lim
  exact Nat.le_of_not_lt (fun bad => Nat.not_le_of_lt
    (Nat.pow_lt_pow_left bad (show 2 ≠ 0 by decide)) lim)

theorem fits {t : Table} (shape : t.d = side sh t.b) (n : Nat) (hn : 0 < n) :
    middle sh n ≤ t.b ^ depth t.d n := by
  have hd := t.wide
  rw [shape] at hd ⊢
  cases sh with
  | rect => exact (rectangular_padding (s:=t.b) hd hn).2.1
  | square => exact (padding hd hn).1

theorem branch (h : RankInput sh q e) (he : 0 < e) (hp : p=0 ∨ Prime p) :
    Nonempty (Branch q e (middle sh) p) := by
  obtain ⟨C,get⟩ := h p hp
  obtain ⟨t,shape,large,pos,unit,cert,r⟩ := get (max C (2^q))
  obtain ⟨big,size⟩ := Nat.max_le.mp large
  exact ⟨⟨t,size,absorb he big r,fits shape,cert,pos,unit⟩⟩

theorem exceptions (h : RankInput sh q e) (he : 0 < e) (L : Nat) (xs : List Nat) :
    ∃ cs : List (Alt q e (middle sh)), ∀ p ∈ xs, Prime p → p ∣ L → ∃ b ∈ cs, b.char = p := by
  induction xs with
  | nil => exact ⟨[],by simp⟩
  | cons p ps ih =>
    obtain ⟨cs,hcs⟩ := ih
    by_cases pick : Prime p ∧ p ∣ L
    · obtain ⟨t⟩ := branch h he (Or.inr pick.1)
      let a : Alt q e (middle sh) := ⟨p,by have := pick.1.1;omega,t⟩
      refine ⟨a::cs,?_⟩
      intro u hu pr dv
      rcases List.mem_cons.mp hu with rfl|mem
      · exact ⟨a,List.mem_cons_self,rfl⟩
      obtain ⟨b,hb,e⟩ := hcs u mem pr dv
      exact ⟨b,List.mem_cons_of_mem _ hb,e⟩
    refine ⟨cs,?_⟩
    intro u hu pr dv
    rcases List.mem_cons.mp hu with rfl|mem
    · exact (pick ⟨pr,dv⟩).elim
    exact hcs u mem pr dv

theorem compile_family (h : RankInput sh q e) (hq : 0 < q) (room : 2*q+1 ≤ e) :
    Nonempty (Family q e (middle sh)) := by
  have he : 0 < e := by omega
  obtain ⟨b⟩ := branch h he (p:=0) (Or.inl rfl)
  obtain ⟨cs,cover⟩ := exceptions h he b.tab.L (List.range (b.tab.L+1))
  refine ⟨⟨hq,room,b,cs,?_⟩⟩
  intro p pr dv
  exact cover p (List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd b.denom dv))) pr dv

structure Kernels (k : Nat) where
  rect : Family (2*k) (4*k+1) FiveBound.width
  square : Family (4*k) (9*k+2) id

theorem compile_pair (hk : 0 < k) (h : External k) : Nonempty (Kernels k) := by
  obtain ⟨r⟩ := compile_family h.1 (by omega) (by omega)
  obtain ⟨s⟩ := compile_family h.2 (by omega) (by omega)
  exact ⟨⟨r,s⟩⟩

def codeFor (a : Family q e w) (m u n N : Nat) (s : Slot → Nat) (k pc : Nat) : Program :=
  TensorTotal.compile pc k ((plan a m u n N).gen s k)

variable {N m u n : Nat}

theorem machine_bound (a : Family q e w) (hn : 0 < N) (hm : m ≤ N) (hw : n ≤ N) :
    (3*(plan a m u n N).fee)^q ≤ (constant a)^q * N^e := by
  rw [constant,Nat.mul_pow,Nat.mul_pow 3, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (merge_bound a.default a.other a.positive a.room hn hm hw)

theorem code_bound (a : Family q e w) (hn : 0 < N) (hm : m ≤ N) (hw : n ≤ N)
    (s : Slot → Nat) (k pc : Nat) :
    (codeFor a m u n N s k pc).length^q ≤
      (5*coeffMerge a.default a.other)^q*N^e := by
  have step := length_le pc k ((plan a m u n N).gen s k)
  rw [Plan.count] at step
  apply Nat.le_trans (Nat.pow_le_pow_left step _)
  rw [Nat.mul_pow,Nat.mul_pow 5, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (merge_bound a.default a.other a.positive a.room hn hm hw)

/-- A field-independent entry point: inputs occupy registers below k.
No zero padding, constants, branch tests or output cells are supplied by
the caller. Every old field register is preserved, as are other tapes. -/
theorem run (a : Family q e w) (hn : 0 < N) (hm : m ≤ N) (hu : u ≤ w N) (hw : n ≤ N)
    {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    (sc : Scalars P) (input : Input F P) {front back : Program}
    {s : Slot → Nat} {k : Nat} {x : Ctrl F P} {v : Data F}
    (pc : x.pc = front.length) (live : Live (domain m u n) s k x.field v) :
    ∃ y j, Segment (code (front ++ codeFor a m u n N s k front.length ++ back) sc input)
      x y j ∧ j ≤ 3*(plan a m u n N).fee ∧ j^q ≤ (constant a)^q*N^e ∧
      y.pc = front.length+(codeFor a m u n N s k front.length).length ∧
      Live (fun z => z ∈ grid m n) ((plan a m u n N).ref s k)
        (k+(plan a m u n N).fee) y.field (product u v) ∧
      (∀ i, i < k → y.field i = x.field i) ∧ y.index = x.index ∧
      y.result = x.result ∧ y.value = x.value := by
  obtain ⟨y,j,seg,lim,ep,ok⟩ := (works a hn hm hu hw).machine sc input (back:=back) pc live
  exact ⟨y,j,seg,lim,Nat.le_trans (Nat.pow_le_pow_left lim _) (machine_bound a hn hm hw),ep,ok⟩

#print axioms absorb
#print axioms fits
#print axioms branch
#print axioms exceptions
#print axioms compile_family
#print axioms compile_pair
#print axioms machine_bound
#print axioms code_bound
#print axioms run
end TensorAVZ
