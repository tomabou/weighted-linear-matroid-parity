import TensorBlocks
import FiveBoundRanks

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Zero extension from arbitrary smaller inputs (no preallocated zero
register is assumed), output restriction, and exact machine cost.
Only the input addresses and size, not the field, enter the program.
-/
namespace TensorKernel
open Lean.Grind TensorTape TensorForms TensorBlocks ParityBridge ParityCode ParityRectRun
  FiveBoundTensor
attribute [local instance] Semiring.natCast Ring.intCast

variable {F P : Type} [Field F] [DecidableEq F] (t : Table)

def domain (m b n : Nat) (x : Slot) := if x.1 then x.2 ∈ grid b n else x.2 ∈ grid m b

instance (m b n : Nat) (x : Slot) : Decidable (domain m b n x) := by
  unfold domain
  split <;> infer_instance

def padded (a : Data F) (m b n : Nat) (x : Slot) : F :=
  if domain m b n x then a x else 0

def expand (h m b n : Nat) : Circuit Slot Slot :=
  tabulate (inputs t h) (fun x => if domain m b n x then var x else nat 0)

def mult (h m b n : Nat) : Circuit Slot Cell :=
  TensorTape.seq (expand t h m b n) (build t h)

theorem expand_ok (h m b n : Nat) :
    Realizes (expand t h m b n) (domain m b n) (fun x => x ∈ inputs t h)
      (fun a : Data F => padded a m b n) := by
  apply tabulate_ok (f:=fun i a => padded a m b n i)
  intro i _
  unfold padded
  by_cases e : domain m b n i
  · simp only [if_pos e]
    exact var_ok e
  simp only [if_neg e]
  simpa only [Semiring.natCast_zero] using (nat_ok (D:=domain m b n) (F:=F) 0)

omit [DecidableEq F] in
theorem pad_eq {N m b n : Nat} (a : Data F) (hb : b ≤ N) {z : Cell} (hz : z ∈ grid m n) :
    product N (padded a m b n) z = product b a z := by
  obtain ⟨hi,hj⟩ := grid_mem.mp hz
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hb
  unfold product
  rw [List.range_add,lin_append]
  have zero : lin ((List.range s).map (fun i => b+i)) (fun k =>
      padded a m b n (false,z.1,k) * padded a m b n (true,k,z.2)) = 0 := by
    apply zero_lin
    intro k hk
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hk
    simp [padded,domain,grid_mem,show ¬b+u<b by omega,Semiring.zero_mul]
  rw [zero,Semiring.add_zero]
  apply congr_lin
  intro k hk
  simp [padded,domain,grid_mem,hi,hj,List.mem_range.mp hk]

theorem mult_ok (v : Valid t F) {h m b n : Nat}
    (hm : m ≤ t.d^h) (hb : b ≤ t.b^h) (hn : n ≤ t.d^h) :
    Realizes (mult t h m b n) (domain m b n) (fun x => x ∈ grid m n)
      (product (F:=F) b) := by
  intro s k w a live
  obtain ⟨y,u,p⟩ := ((expand_ok t _ _ _ _).seq (correct t v h)) s k w a live
  refine ⟨y,u,?_⟩
  intro z hz
  have zz := grid_mem.mp hz
  have e := p z (grid_mem.mpr ⟨Nat.lt_of_lt_of_le zz.1 hm,Nat.lt_of_lt_of_le zz.2 hn⟩)
  exact ⟨e.1,e.2.trans (pad_eq a hb hz)⟩

def beforeFee := formFee t.cap t.L (t.d*t.b)
def afterFee := formFee t.cap t.L t.r
def overhead := t.r*(2*beforeFee t)+afterFee t+7

theorem input_bound (h : Nat) : (inputs t h).length ≤ 2*(t.d^h)^2 := by
  simp only [inputs,List.length_append,List.length_map,grid_length]
  rw [Nat.two_mul,Nat.pow_two]
  have s := Nat.pow_le_pow_left t.le h
  exact Nat.add_le_add (Nat.mul_le_mul_left _ s) (Nat.mul_le_mul_right _ s)

theorem before_bound (h k : Nat) :
    (before t h k).fee ≤ (2*beforeFee t)*(t.d^h)^2 := by
  have lim : (before t h k).fee ≤ (inputs t h).length*beforeFee t := by
    apply tabulate_fee
    intro i _
    have e : (block t i.1).length = t.d*t.b := by
      cases i.1 <;> simp [block,rows,cols,grid_length,Nat.mul_comm]
    simpa only [beforeFee,e] using form_fee t.L (t.src i.1 k) (combine t i) (block t i.1)
  exact Nat.le_trans (Nat.le_trans lim (Nat.mul_le_mul_right _ (input_bound t h)))
    (Nat.le_of_eq (by ac_rfl))

theorem after_bound (h : Nat) :
    (after t h).fee ≤ afterFee t*(t.d^(h+1))^2 := by
  rw [Nat.mul_comm,Nat.pow_two,←grid_length (t.d^(h+1)) (t.d^(h+1))]
  apply tabulate_fee
  intro i _
  simpa only [afterFee,List.length_range] using
    form_fee t.L (t.dst (head t i)) (fun k => (k,tail t i)) (List.range t.r)

theorem expand_bound (h m b n : Nat) :
    (expand t h m b n).fee ≤ 6*(t.d^h)^2 := by
  have lim : (expand t h m b n).fee ≤ (inputs t h).length*3 := by
    apply tabulate_fee
    intro i _
    split <;> simp [var,nat_fee]
  have p := Nat.le_trans lim (Nat.mul_le_mul_right _ (input_bound t h))
  omega

theorem subcost (h : Nat) :
    (build t (h+1)).fee ≤ t.r*(build t h).fee +
      (t.r*(2*beforeFee t)+afterFee t)*(t.d^(h+1))^2 := by
  let x := (t.d^(h+1))^2
  have step : (t.d^h)^2 ≤ x :=
    Nat.pow_le_pow_left (Nat.pow_le_pow_right (show 0 < t.d by have := t.wide;omega)
      (Nat.le_succ h)) _
  have lim := gather_le (List.range t.r)
    (fun k => TensorTape.seq (before t h k) (build t h))
    (n:=(2*beforeFee t)*x+(build t h).fee)
    (fun k _ => Nat.add_le_add_right (Nat.le_trans (before_bound t h k)
      (Nat.mul_le_mul_left _ step)) _)
  rw [List.length_range] at lim
  apply Nat.le_trans (Nat.add_le_add lim (after_bound t h))
  rw [Nat.mul_add,Nat.add_mul,←Nat.mul_assoc t.r (2*beforeFee t)]
  unfold x
  omega

theorem priced (h m b n : Nat) :
    (mult t h m b n).fee ≤ charge t.d t.r (overhead t) h := by
  induction h with
  | zero =>
    have e := expand_bound t 0 m b n
    simp only [Nat.pow_zero,Nat.one_pow,Nat.mul_one] at e
    change (expand t 0 m b n).fee+1 ≤ overhead t
    unfold overhead
    omega
  | succ h ih =>
    have lim : (build t h).fee ≤ charge t.d t.r (overhead t) h :=
      Nat.le_trans (Nat.le_add_left _ _) ih
    have term := Nat.mul_le_mul_left t.r lim
    have now := Nat.add_le_add (expand_bound t (h+1) m b n) (subcost t h)
    apply Nat.le_trans now
    rw [charge]
    unfold overhead at *
    rw [Nat.add_mul _ 7]
    omega

theorem bound {q e : Nat} (hq : 0 < q) (large : 2^q ≤ t.d)
    (room : 2*q+1 ≤ e) (rank : t.r^q ≤ t.d^e) {N : Nat} (hN : 0 < N)
    (m b n : Nat) :
    (mult t (depth t.d N) m b n).fee^q ≤ (coeff t.d (overhead t) e)^q*N^e :=
  Nat.le_trans (Nat.pow_le_pow_left (priced t _ m b n) _)
    (kernel hq t.wide large room rank hN)

def program (h m b n : Nat) (s : Slot → Nat) (k : Nat) : Program :=
  emit k ((mult t h m b n).gen s k)

theorem program_len (h m b n : Nat) (s : Slot → Nat) (k : Nat) :
    (program t h m b n s k).length = (mult t h m b n).fee := by
  rw [program,emitted,Circuit.count]

variable [IntModule P] [LE P] [DecidableLE P]

theorem execute (v : Valid t F) {h m b n : Nat}
    (hm : m ≤ t.d^h) (hb : b ≤ t.b^h) (hn : n ≤ t.d^h)
    (sc : Scalars P) (u : Input F P) {front back : Program}
    {s : Slot → Nat} {k : Nat} {x : Ctrl F P} {a : Data F}
    (pc : x.pc = front.length) (aok : Live (domain m b n) s k x.field a) :
    ∃ y, Segment (code (front ++ program t h m b n s k ++ back) sc u)
        x y (mult t h m b n).fee ∧
      Live (fun z => z ∈ grid m n) ((mult t h m b n).ref s k)
        (k+(mult t h m b n).fee) y.field (product b a) ∧
      y.pc = x.pc+(mult t h m b n).fee ∧ y.index = x.index ∧
      y.result = x.result ∧ y.value = x.value :=
  (mult_ok t v hm hb hn).machine sc u pc aok

#print axioms expand_ok
#print axioms pad_eq
#print axioms mult_ok
#print axioms input_bound
#print axioms before_bound
#print axioms after_bound
#print axioms expand_bound
#print axioms subcost
#print axioms priced
#print axioms bound
#print axioms program_len
#print axioms execute
end TensorKernel
