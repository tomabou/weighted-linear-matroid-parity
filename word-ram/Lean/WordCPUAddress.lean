import WordCPUStage
import FiveMachine

/-!
The source program has no multiplication or indirect input read producing
a natural index: aside from literals its only growth operation is increment.
Price operations do not grow indices. This bound uses the actual source
instruction semantics and therefore applies even across price steps. It
does not claim that those price steps have been compiled.
-/
namespace WordRAM.Address
open Ordinary ParityCode Lean.Grind ParitySquare

def base : Adr → Nat
  | .reg i | .ptr i => i

def span : Inst → Nat
  | .lit d z | .iszero d z => base d + z
  | .one d | .unitW d | .emit d => base d
  | .mov d a | .inc d a | .dec d a | .inv d a | .weight d a | .half d a =>
      base d + base a
  | .entry d a c | .plus d a c | .minus d a c | .prod d a c | .addW d a c | .subW d a c =>
      base d + base a + base c
  | .le a c z | .leW a c z => base a + base c + z
  | .jump z => z
  | .yes | .no | .abort => 0

def price : Inst → Bool
  | .weight .. | .unitW .. | .addW .. | .subW .. | .half .. | .leW .. => true
  | _ => false

def static (p : Program) := (p.map span).sum

theorem static_ok (p : Program) (i : Nat) :
    span (p.getD i .abort) ≤ static p := by
  induction p generalizing i with
  | nil => simp [List.getD,span,static]
  | cons a p ih =>
    change _ ≤ span a + static p
    cases i with
    | zero => exact Nat.le_add_right _ _
    | succ i => exact Nat.le_trans (ih i) (Nat.le_add_left _ _)

theorem ok {b : Nat} (op : Inst) (s : Small b (span op)) (l : price op = false) :
    ordinary b op := by
  have eq (a : Adr) : addressOK b a ↔ base a < 2^b := by cases a <;> rfl
  cases op <;> simp only [Small,span,price,ordinary,eq] at * <;> first | contradiction | trivial | omega

variable {F P : Type} {x y : Ctrl F P} {u : Input F P} {p : Program} {t n b : Nat}

def Bounded (x : Ctrl F P) (n : Nat) := x.pc ≤ n ∧ ∀ i, x.index i ≤ n

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

set_option maxHeartbeats 1200000 in
theorem growth {op : Inst} (prev : Bounded x n) (h : span op ≤ n)
    (step : ParityCode.decode sc u x op = .step y) :
    Bounded y (n+1) := by
  obtain ⟨pc,ix⟩ := prev
  have after (a : Adr) : x.index (a.atReg x.index) ≤ n := ix _
  cases op <;> simp only [ParityCode.decode,span] at step h
  all_goals try split at step
  all_goals try contradiction
  all_goals cases step
  all_goals
    constructor
    · dsimp only; omega
    intro i
    first
    | exact Nat.le_succ_of_le (ix i)
    | simp only [ParityMachine.put]; split
      · first
        | exact Nat.succ_le_succ (after _)
        | exact Nat.le_succ_of_le (after _)
        | exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_succ_of_le (after _))
        | omega
      exact Nat.le_succ_of_le (ix i)

def initial (p : Program) (u : Input F P) := static p + u.m + u.n

inductive Prefix (p : Program) (sc : Scalars P) (u : Input F P) : Nat → Ctrl F P → Prop where
  | start : Prefix p sc u 0 u.start
  | step {t : Nat} {x y : Ctrl F P} (pre : Prefix p sc u t x)
      (act : code p sc u x = .step y) : Prefix p sc u (t+1) y

theorem prefix_bound (reach : Prefix p sc u t x) :
    Bounded x (initial p u + t) := by
  induction reach with
  | start =>
    constructor
    · exact Nat.zero_le _
    intro i
    simp only [Input.start,initial,Input.n]
    split <;> first | omega | split <;> omega
  | @step t x y _ act ih =>
    have le : span (p.getD x.pc .abort) ≤ initial p u + t :=
      Nat.le_trans (static_ok p x.pc) (by unfold initial; omega)
    exact growth ih le act

theorem address (reach : Prefix p sc u t x) (room : Small b (initial p u + t)) :
    Size b u x := by
  obtain ⟨pc,ix⟩ := prefix_bound reach
  refine ⟨room.down ?_,room.down ?_,room.down ?_,room.down pc,fun i => room.down (ix i)⟩
  all_goals unfold initial Input.n; omega

open Native
variable {f : Nat}

theorem ordinary_prefix (reach : Prefix p sc u t x) (room : Small b (initial p u + t))
    (plain : price (p.getD x.pc .abort) = false)
    (C : Codec F f) (weights : Ix b → Word b) (H : File b) :
    Do C ⟨image b C u,weights⟩ (lower b C x) H (.ordinary (p.getD x.pc .abort))
      (lift H (project b C (code p sc u x))) 1 := by
  have h := ok _ (room.down (Nat.le_trans (static_ok p x.pc) (by unfold initial; omega))) plain
  unfold code
  rw [← simulate sc C (address reach room) _ h]
  exact .core _

def bits (p : Program) (A n : Nat) :=
  ((static p + 2 + A).log2 + 1) + (n.log2 + 1)*5

omit [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem fits_time {A k : Nat} (hk : 0 < k) (legal : u.Legal)
    (time : t^(2*k) ≤ (A*u.m)^(2*k) * u.n^(5*k+2)) :
    Small (bits p A u.n) (initial p u + t) := by
  have hm := legal.2.1
  have hn := Nat.lt_of_lt_of_le legal.1 hm
  have t0 : t ≤ (A*u.m) * (u.n^4) := by
    apply (Nat.pow_le_pow_iff_left (by omega : 2*k ≠ 0)).mp
    rw [Nat.mul_pow,← Nat.pow_mul]
    exact Nat.le_trans time (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by omega)))
  have t1 : t ≤ A * (u.n^5) := by
    have e : u.n^5 = u.n * u.n^4 := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [e,← Nat.mul_assoc]
    exact Nat.le_trans t0 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm))
  have s1 : static p ≤ static p * u.n^5 := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (static p) (Nat.one_le_pow 5 u.n hn)
  have n1 : u.n ≤ u.n^5 := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right hn (by decide : 1 ≤ 5)
  have gap : initial p u + t ≤ (static p + 2 + A)*u.n^5 := by
    rw [Nat.add_mul,Nat.add_mul]
    unfold initial
    omega
  have top : static p + 2 + A < 2^((static p + 2 + A).log2 + 1) :=
    (Nat.log2_lt (by omega)).mp (by omega)
  have width : u.n < 2^(u.n.log2 + 1) := (Nat.log2_lt (Nat.ne_of_gt hn)).mp (by omega)
  unfold Small bits
  rw [Nat.pow_add,Nat.pow_mul]
  exact Nat.lt_of_le_of_lt gap (Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_right top (Nat.pow_pos hn))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt width) _)))

/-- Every reached ordinary step on a successful source execution fits in
logarithmic address width and projects to the native machine with cost one.
The conclusion is conditional only on the actual source time theorem,
not an independent bound on its registers. -/
theorem solved_width {A k : Nat} (f : Nat) (hk : 0 < k) (legal : u.Legal)
    (done : FiveMachine.Solved p k A sc u) :
    let b := bits p A u.n
    ∃ t ans, Walk (code p sc u) u.start t ans ∧ u.right ans ∧
    ∀ i ≤ t, ∀ y, Prefix p sc u i y → Size b u y ∧
      (price (p.getD y.pc .abort) = false →
        ∀ (C : Codec F f) (weights : Ix b → Word b) (H : File b),
        Do C ⟨image b C u,weights⟩ (lower b C y) H (.ordinary (p.getD y.pc .abort))
          (lift H (project b C (code p sc u y))) 1) := by
  obtain ⟨t,ans,run,correct,time⟩ := done
  refine ⟨t,ans,(FiveMachine.run_iff.mp run).1,correct,?_⟩
  intro i le y pre
  have cap := (fits_time (p := p) hk legal time).down (Nat.add_le_add_left le (initial p u))
  exact ⟨address pre cap,ordinary_prefix pre cap⟩

#print axioms solved_width
#print axioms prefix_bound
#print axioms ordinary_prefix
end WordRAM.Address
