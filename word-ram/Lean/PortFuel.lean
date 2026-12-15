import PortPrefix
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
A prefix-driven alternative to prebuilding a finite phase plan.
The engine is unpriced and has no supplied fuel. A non-final instruction
group must append at least one logged action. No per-parent restart of the
ledger, no per-phase time bound, and no final-plan existence are assumed.
-/
namespace PortFuel
open Lean.Grind PortBill PortPrefix ParityCode
open PhaseMachine (Action Bill)
open SinglePortDriver (Driver)
open PortAdaptive (factor)

inductive Move (F P T S : Type) where
  | broken
  | next (state : T)
  | done (output : S) (finalBook : Book F P)

structure Engine (F P S T : Type) where
  enter : S → T
  observe : T → Book F P
  raw : T → Move F P T S

variable {F P S T J : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P]
  {d : Driver F P S J} {a : Engine F P S T} {u : Input F P}
  {sc : Scalars P} {I : S → Prop} {K : S → T → Prop}

def op (a : Engine F P S T) (n : Nat) (x : T) : Action T S :=
  match a.raw x with
  | .broken => .broken
  | .next y => .next y (diff (spent n (a.observe y)) (spent n (a.observe x)))
  | .done t w => .done t (diff (tab n w) (spent n (a.observe x)))

def remaining (a : Engine F P S T) (n : Nat) (x : T) :=
  diff (ceiling n) (spent n (a.observe x))
def fuel (a : Engine F P S T) (n : Nat) (x : T) := (remaining a n x).scan

structure Local (d : Driver F P S J) (a : Engine F P S T)
    (u : Input F P) (sc : Scalars P) (I : S → Prop) (K : S → T → Prop) : Prop where
  boot : u.m%2 = 0 → I (SinglePortDriver.start d u) ∧
    d.sources (SinglePortDriver.start d u) = u.m
  enter : ∀ s, I s → 0 < d.sources s → K s (a.enter s)
  checked : ∀ s, I s → 0 < d.sources s → ∀ x, K s x → Certified u.m u.n (a.observe x)
  step : ∀ s, I s → 0 < d.sources s → ∀ x, K s x →
    match a.raw x with
    | .broken => False
    | .next y => K s y ∧ Extends (a.observe x) (a.observe y) ∧
        size (a.observe x) < size (a.observe y)
    | .done t w => I t ∧ d.sources s = d.sources t + 2 ∧ Extends (a.observe x) w ∧
        Certified u.m u.n w
  finish : ∀ s, I s → d.sources s = 0 →
    TerminalOddCheck.accept (SinglePortStart.augmented u) u.rows
      (SinglePortStart.ordinary u ++ SinglePortStart.units u) (SinglePortStart.fullCost u sc)
      (d.basis s) (d.certificate s) = true

theorem contract (h : Local d a u sc I K) (legal : u.Legal)
    {s : S} (ok : I s) (active : 0 < d.sources s) :
    PhaseMachine.Contract (op a u.n) (K s) (fun t => I t ∧ d.sources s = d.sources t + 2)
      (fuel a u.n) (remaining a u.n) := by
  constructor
  intro x good
  have now := h.checked s ok active x good
  have next := h.step s ok active x good
  unfold op
  cases ex : a.raw x with
  | broken => rw [ex] at next; exact next
  | done t w =>
    rw [ex] at next
    obtain ⟨inv,dec,_,saved⟩ := next
    exact ⟨⟨inv,dec⟩,last (bounded legal.1 legal.2.1 saved)⟩
  | next y =>
    rw [ex] at next
    obtain ⟨inv,grows,strict⟩ := next
    have later := h.checked s ok active y inv
    have cap := spent_bound legal.1 legal.2.1 later
    have step := progress (Nat.lt_of_lt_of_le legal.1 legal.2.1) now later grows
    refine ⟨inv,?_,carry step.1 cap⟩
    have lt := step.2 strict
    have le := cap.1
    simp only [fuel,remaining,diff]
    omega

theorem complete (h : Local d a u sc I K) (legal : u.Legal)
    {s : S} (ok : I s) (active : 0 < d.sources s) :
    ∃ t w, PhaseMachine.run (op a u.n) (fuel a u.n (a.enter s)+1) (a.enter s) = some (t,w) ∧
      (I t ∧ d.sources s = d.sources t + 2) ∧ w.LE (remaining a u.n (a.enter s)) :=
  PhaseMachine.total _ _ _ _ _ (contract h legal ok active)
    (h.enter s ok active) (Nat.lt_succ_self _)

def prices (n c deg R : Nat) : Bill :=
  let p := rent n R
  let z := factor c deg n
  ⟨z*p.scan,z*p.factors,z*p.rebuilds,z*p.index⟩

theorem scale (p : Bill) (n c deg R : Nat) :
    cost p (prices n c deg R) = factor c deg n * cost p (rent n R) := by
  simp only [prices,cost,Bill.price,Nat.mul_add,Nat.mul_left_comm]

def install (d : Driver F P S J) (a : Engine F P S T) (n c deg R : Nat) : Driver F P S J :=
  let p := prices n c deg R
  PhaseMachine.install d (op a n) a.enter (fuel a n) p.scan p.factors p.rebuilds p.index

theorem bridge (h : Local d a u sc I K) (legal : u.Legal)
    (c deg : Nat) (R : Nat → Nat) :
    SinglePortDriver.Local (install d a u.n c deg (R u.n)) u sc I
      (PortDriverLink.Unit (2000000*c) deg R u.n) := by
  let p := prices u.n c deg (R u.n)
  apply PhaseMachine.bridge d (op a u.n) a.enter (fuel a u.n)
    p.scan p.factors p.rebuilds p.index u sc I K (remaining a u.n)
  refine ⟨h.boot,?_,fun _ is active => contract h legal is active,h.finish⟩
  intro s inv pos
  refine ⟨h.enter s inv pos,?_⟩
  change cost (remaining a u.n (a.enter s)) (prices u.n c deg (R u.n)) ≤ _
  rw [scale,←PortAdaptive.price_eq]
  exact Nat.mul_le_mul_left _ (PortBill.charge (Nat.lt_of_lt_of_le legal.1 legal.2.1)
    (avail _ _) (R u.n))

#print axioms contract
#print axioms complete
#print axioms bridge
end PortFuel
