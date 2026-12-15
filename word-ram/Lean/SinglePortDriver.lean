import SinglePortStart
import TerminalOddCheck
import FiveBoundKernels
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Executable outer-loop driver. The local phase and cost refinements
are explicit, and terminal correctness is derived from the actual table. -/
namespace SinglePortDriver
open Lean.Grind ParityLayout ParityCode ParityBud ParityPad ParityPenalty
open SinglePortStart (augmented ordinary units fullCost)
variable {F P S J : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

structure Driver (F P S J : Type) where
  boot : List Nat → (Nat → Nat → F) → S
  sources : S → Nat
  phase : S → Option (S × Nat)
  basis : S → Pairs Nat
  certificate : S → TerminalOddCheck.Data Nat Nat F P J

variable (d : Driver F P S J) (u : Input F P) (sc : Scalars P)

def start : S := d.boot (SinglePortStart.roots u) (SinglePortStart.init u)
def output (s : S) : Answer := decode u.G (extra u) u.w (penalty u sc) (d.basis s)

/-- Outer none is a failure, distinct from a successful infeasibility result. -/
def run : Nat → S → Option (Answer × Nat)
  | 0, s => if d.sources s = 0 then some (output d u sc s,0) else none
  | k+1, s =>
    if d.sources s = 0 then some (output d u sc s,0) else
      (d.phase s).bind fun (t,w) =>
        (run k t).map fun (ans,r) => (ans,w+r)

def solve : Option (Answer × Nat) :=
  if u.m % 2 = 1 then some (none,0) else run d u sc (u.m / 2) (start d u)

structure Local (I : S → Prop) (period : Nat) : Prop where
  boot : u.m % 2 = 0 → I (start d u) ∧ d.sources (start d u) = u.m
  step : ∀ s, I s → 0 < d.sources s →
    ∃ t w, d.phase s = some (t,w) ∧ I t ∧ d.sources s = d.sources t + 2 ∧ w ≤ period
  finish : ∀ s, I s → d.sources s = 0 →
    TerminalOddCheck.accept (augmented u) u.rows (ordinary u ++ units u) (fullCost u sc)
        (d.basis s) (d.certificate s) = true

theorem loop {I : S → Prop} {period : Nat} (h : Local d u sc I period)
    (even : u.m % 2 = 0) {s : S} (hs : I s) {k : Nat} (f : d.sources s ≤ 2*k) :
    ∃ ans w, run d u sc k s = some (ans,w) ∧ u.right ans ∧ w ≤ k * period := by
  have terminal : ∀ t, I t → d.sources t = 0 → u.right (output d u sc t) := by
    intro t inv done
    exact SinglePortStart.finish u sc even (TerminalOddCheck.sound _ _ _ _ _ _ (h.finish t inv done))
  induction k generalizing s with
  | zero =>
    have done : d.sources s = 0 := by omega
    exact ⟨_,0,by simp [run,done],terminal s hs done,by simp⟩
  | succ k ih =>
    by_cases done : d.sources s = 0
    · exact ⟨_,0,by simp [run,done],terminal s hs done,Nat.zero_le _⟩
    obtain ⟨t,w,eq,inv,dec,lim⟩ := h.step s hs (by omega)
    obtain ⟨ans,r,ret,correct,bill⟩ := ih inv (by omega)
    refine ⟨ans,w+r,by simp [run,done,eq,ret],correct,?_⟩
    rw [Nat.succ_mul, Nat.add_comm w r]
    exact Nat.add_le_add bill lim

theorem solve_spec {I : S → Prop} {period : Nat} (h : Local d u sc I period) :
    ∃ ans w, solve d u sc = some (ans,w) ∧ u.right ans ∧ w ≤ u.m/2 * period := by
  unfold solve
  split
  next odd =>
    exact ⟨none,0,rfl,ParityPad.sound u (ParityPad.odd u odd),Nat.zero_le _⟩
  next n =>
    have even : u.m % 2 = 0 := by omega
    obtain ⟨inv,src⟩ := h.boot even
    exact loop d u sc h even inv (by omega)

/-- The cost is the recorded charge, not yet instruction count. -/
theorem precision {k C : Nat} (hk : 0 < k) (R : Nat → Nat)
    (hr : ∀ n, 0 < n → R n ^ (2*k) ≤ C^(2*k) * n^(4*k+1))
    (scale degree : Nat) :
    ∃ A, 0 < A ∧ ∀ (F P S J : Type) [Field F] [DecidableEq F] [IntModule P]
      [LE P] [DecidableLE P] [DecidableEq P] [LT P] [Std.IsLinearOrder P]
      [Std.LawfulOrderLT P] [OrderedAdd P]
      (d : Driver F P S J) (u : Input F P) (sc : Scalars P) (I : S → Prop)
      (init final : Nat), 0 < u.m → 0 < u.n →
      let B := scale * (u.n.log2+1)^degree *
        FiveBound.phase u.n (FiveBound.width u.n) (R u.n) 0
      Local d u sc I B → init + final ≤ B →
      ∃ ans w, solve d u sc = some (ans,w) ∧ u.right ans ∧
        (init+w+final)^(2*k) ≤ (A*u.m)^(2*k) * u.n^(5*k+2) := by
  have rates : FiveBoundKernels.At k R (fun _ => 0) C 0 := by
    constructor
    · exact hr
    · intro n _
      simp [Nat.zero_pow (show 0 < 4*k by omega)]
  obtain ⟨A,pos,time⟩ := FiveBoundKernels.precision hk rates (2*scale) degree
  refine ⟨A,pos,?_⟩
  intro F P S J _ _ _ _ _ _ _ _ _ _ d u sc I init final hm hn B localProof ends
  obtain ⟨ans,w,ret,correct,lim⟩ := solve_spec d u sc localProof
  refine ⟨ans,w,ret,correct,time _ _ _ hn ?_⟩
  have h : init+w+final ≤ (u.m+1)*B := by
    rw [Nat.succ_mul]
    have le := Nat.mul_le_mul_right B (show u.m / 2 ≤ u.m by omega)
    omega
  apply Nat.le_trans h
  change (u.m+1) * (scale * (u.n.log2+1)^degree * _) ≤ _
  have e : (2*scale) * u.m * (u.n.log2+1)^degree *
      FiveBound.phase u.n (FiveBound.width u.n) (R u.n) 0 =
      (2*u.m) * (scale * (u.n.log2+1)^degree *
        FiveBound.phase u.n (FiveBound.width u.n) (R u.n) 0) := by ac_rfl
  rw [e]
  exact Nat.mul_le_mul_right _ (by omega)

#print axioms loop
#print axioms solve_spec
#print axioms precision
end SinglePortDriver
