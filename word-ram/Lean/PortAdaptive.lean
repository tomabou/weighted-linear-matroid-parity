import PortBill
import PortDriverLink
import ParityPrice
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
An installed phase uses the adaptive store, not the dense reference,
for its result. The dense history in `charge` is a ghost annotation used
only to specify the number of primitive instructions a replay may take.
It does not supply any next action or answer. The missing uniform program,
the local search invariants, and their instruction-level simulation remain
explicit hypotheses. No hypothesis is a global running-time inequality.
-/
namespace PortAdaptive
open Lean.Grind ParityCode FiveAdaptive PortBill PortDriverLink
open ParityPrice (Lex)
open SinglePortDriver (Driver)

structure Controller (F P S : Type) where
  matrix : S → FiveStore.Mat F
  plan : S → Plan F (Lex P) S

def factor (c deg n : Nat) := c*(n.log2+1)^deg

variable {F P S J : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

def trace (a : Controller F P S) (s : S) := model (a.matrix s) (a.plan s)

def charge (a : Controller F P S) (s : S) (n c deg R k : Nat) :=
  factor c deg n * cost (invoice (physical n) k (trace a s)) (rent n R)

def install (d : Driver F P S J) (a : Controller F P S) (n c deg R : Nat) :
    Driver F P S J :=
  {d with phase := fun s =>
    (play (FiveBound.width n) (FiveStore.initial (a.matrix s)) (a.plan s)).map (fun r =>
      (r.1,charge a s n c deg R r.2.2))}

structure Local (d : Driver F P S J) (a : Controller F P S)
    (u : Input F P) (sc : Scalars P) (I : S → Prop) : Prop where
  boot : u.m%2 = 0 → I (SinglePortDriver.start d u) ∧
    d.sources (SinglePortDriver.start d u) = u.m
  shape : ∀ s, I s → 0 < d.sources s →
    Nonempty (PortTrace.Schedule (lines u.m u.n) (physical u.n) (trace a s))
  enabled : ∀ s, I s → 0 < d.sources s →
    FiveStoreLayout.Pivots (a.matrix s) (trace a s).edits
  progress : ∀ s, I s → 0 < d.sources s →
    I (trace a s).value ∧ d.sources s = d.sources (trace a s).value + 2
  finish : ∀ s, I s → d.sources s = 0 →
    TerminalOddCheck.accept (SinglePortStart.augmented u) u.rows
      (SinglePortStart.ordinary u ++ SinglePortStart.units u) (SinglePortStart.fullCost u sc)
      (d.basis s) (d.certificate s) = true

variable {d : Driver F P S J} {a : Controller F P S}
  {u : Input F P} {sc : Scalars P} {I : S → Prop}

theorem price_eq (n c deg : Nat) (R : Nat → Nat) :
    factor c deg n * (2000000*FiveBound.phase n (FiveBound.width n) (R n) 0) =
    PortDriverLink.Unit (2000000*c) deg R n := by
  unfold factor PortDriverLink.Unit
  ac_rfl

omit [LT P] [Std.LawfulOrderLT P] in
theorem refine_local (h : Local d a u sc I) (legal : u.Legal)
    (c deg : Nat) (R : Nat → Nat) :
    SinglePortDriver.Local (install d a u.n c deg (R u.n)) u sc I
      (PortDriverLink.Unit (2000000*c) deg R u.n) := by
  refine ⟨h.boot,?_,h.finish⟩
  intro s inv pos
  obtain ⟨hist⟩ := h.shape s inv pos
  obtain ⟨t,k,w,_,_,budget⟩ := PortBill.execute legal.1 legal.2.1
    (a.matrix s) (a.plan s) hist (h.enabled s inv pos)
  obtain ⟨ok,drop⟩ := h.progress s inv pos
  refine ⟨(trace a s).value,charge a s u.n c deg (R u.n) k,?_,ok,drop,?_⟩
  · simp only [install,w,Option.map_some,trace]
  · rw [←price_eq]
    exact Nat.mul_le_mul_left _ (PortBill.charge (Nat.lt_of_lt_of_le legal.1 legal.2.1)
      budget (R u.n))

structure Body (body : Program) (u : Input F P) (sc : Scalars P)
    (c deg : Nat) (R : Nat → Nat) where
  S : Type
  J : Type
  d : Driver F P S J
  a : Controller F P S
  inv : S → Prop
  init : Nat
  final : Nat
  semantics : Local d a u sc inv
  machine : Replay body (install d a u.n c deg (R u.n)) u sc init final
  endpoints : init+final ≤ factor c deg u.n * u.n^2

variable {body : Program} {c deg : Nat} {R : Nat → Nat}

def package (h : Body body u sc c deg R) (legal : u.Legal) :
    LocalBody body u sc (PortDriverLink.Unit (2000000*c) deg R u.n) where
  S := h.S
  J := h.J
  d := install h.d h.a u.n c deg (R u.n)
  inv := h.inv
  init := h.init
  final := h.final
  semantic := refine_local h.semantics legal c deg R
  instructions := h.machine
  overhead := by
    rw [←price_eq]
    apply Nat.le_trans h.endpoints
    apply Nat.mul_le_mul_left
    have hn := Nat.lt_of_lt_of_le legal.1 legal.2.1
    have := Nat.le_mul_of_pos_right (u.n^2) (FiveBound.width_pos hn)
    unfold FiveBound.phase
    omega

def Uniform (body : Program) (c deg : Nat) (R : Nat → Nat) : Prop :=
  ∀ (F P : Type) [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    (u : Input F P) (sc : Scalars P), u.Legal → u.m%2 = 0 →
    Nonempty (Body body u sc c deg R)

theorem compiled (h : Uniform body c deg R) : UniformBody body (2000000*c) deg R := by
  intro F P _ _ _ _ _ _ _ _ _ _ u sc legal even
  obtain ⟨impl⟩ := h F P u sc legal even
  exact ⟨package impl legal⟩

def Construction : Prop :=
  ∀ k : Nat, 0 < k → ∃ (body : Program) (c deg C : Nat) (R : Nat → Nat),
    (∀ n, 0 < n → R n^(2*k) ≤ C^(2*k)*n^(4*k+1)) ∧ Uniform body c deg R

theorem target (h : Construction) : FiveMachine.Goal := by
  apply PortDriverLink.target
  intro k hk
  obtain ⟨p,z,l,A,rect,r,u⟩ := h k hk
  exact ⟨p,2000000*z,l,A,rect,r,compiled u⟩

#print axioms refine_local
#print axioms compiled
#print axioms target
end PortAdaptive
