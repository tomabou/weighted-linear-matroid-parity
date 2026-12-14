import PortFuel
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Instruction replay at the granularity of individual unpriced engine
transitions. The cost of each transition is computed from its transcript
increment. No phase replay hypothesis is needed. The three genuinely
local compilation duties are entry, transition and exit.
-/
namespace PortMicro
open Lean.Grind ParityCode ParityRectRun PortController PortFuel PortBill
open PhaseMachine (Action Bill)
open SinglePortDriver (Driver)
open PortDriverLink (ExitShape)

theorem additive (a b p : Bill) : cost (a.add b) p = cost a p + cost b p := by
  simp only [cost,Bill.add,Bill.price,Nat.add_mul]
  omega

variable {F P S T J : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] [OrderedAdd P]
  {body : Program} {u : Input F P} {sc : Scalars P}
  {d : Driver F P S J} {a : Engine F P S T} {p : Bill} {init final : Nat}

structure Steps (body : Program) (u : Input F P) (sc : Scalars P)
    (d : Driver F P S J) (a : Engine F P S T) (p : Bill) (init final : Nat) where
  atBoundary : S → Ctrl F P → Prop
  inside : T → Ctrl F P → Prop
  boot : ∀ x, Entry sc u x →
    ∃ y j, Segment (step body sc u) x y j ∧ j ≤ init ∧
      atBoundary (SinglePortDriver.start d u) y
  enter : ∀ s x, atBoundary s x → 0 < d.sources s → inside (a.enter s) x
  next : ∀ t x, inside t x → match op a u.n t with
    | .broken => True
    | .next v b =>
      ∃ y j, Segment (step body sc u) x y j ∧ j ≤ cost b p ∧ inside v y
    | .done s b =>
      ∃ y j, Segment (step body sc u) x y j ∧ j ≤ cost b p ∧ atBoundary s y
  done : ∀ s x, atBoundary s x → d.sources s = 0 →
    ∃ y j, Segment (step body sc u) x y j ∧ j ≤ final ∧
      ExitShape u y ∧ selected u y.field = d.basis s

theorem phase (h : Steps body u sc d a p init final)
    {t : T} {x : Ctrl F P} {s : S} {b : Bill} {k : Nat}
    (inside : h.inside t x)
    (ret : PhaseMachine.run (op a u.n) k t = some (s,b)) :
    ∃ y j, Segment (step body sc u) x y j ∧ j ≤ cost b p ∧ h.atBoundary s y := by
  induction k generalizing t x b with
  | zero => simp [PhaseMachine.run] at ret
  | succ k ih =>
    have localStep := h.next t x inside
    cases act : op a u.n t with
    | broken => simp [PhaseMachine.run,act] at ret
    | done e bill =>
      simp only [PhaseMachine.run,act,Option.some.injEq,Prod.mk.injEq] at ret
      rw [act] at localStep
      obtain ⟨rfl,rfl⟩ := ret
      exact localStep
    | next v bill =>
      rw [act] at localStep
      obtain ⟨z,j,step1,lim1,inv⟩ := localStep
      cases rest : PhaseMachine.run (op a u.n) k v with
      | none => simp [PhaseMachine.run,act,rest] at ret
      | some val =>
        obtain ⟨e,fee⟩ := val
        simp only [PhaseMachine.run,act,rest,Option.map_some,Option.some.injEq,Prod.mk.injEq] at ret
        obtain ⟨rfl,rfl⟩ := ret
        obtain ⟨y,l,step2,lim2,last⟩ := ih inv rest
        refine ⟨y,l+j,join step1 step2,?_,last⟩
        rw [additive]
        omega

def replay {c deg R : Nat} (h : Steps body u sc d a (prices u.n c deg R) init final) :
    PortDriverLink.Replay body (install d a u.n c deg R) u sc init final where
  related := h.atBoundary
  boot := h.boot
  done := h.done
  take := by
    intro s x e w atS active ok
    let t := a.enter s
    let k := fuel a u.n t+1
    let price := prices u.n c deg R
    change (PhaseMachine.run (op a u.n) k t).map
      (fun r => (r.1,cost r.2 price)) = some (e,w) at ok
    cases ret : PhaseMachine.run (op a u.n) k t with
    | none => rw [ret] at ok; contradiction
    | some r =>
      obtain ⟨s',b⟩ := r
      simp only [ret,Option.map_some,Option.some.injEq,Prod.mk.injEq] at ok
      obtain ⟨rfl,rfl⟩ := ok
      exact phase h (h.enter s x atS active) ret

variable [DecidableEq P]

structure Body (body : Program) (u : Input F P) (sc : Scalars P)
    (c deg : Nat) (R : Nat → Nat) where
  S : Type
  T : Type
  J : Type
  d : Driver F P S J
  a : Engine F P S T
  inv : S → Prop
  openInv : S → T → Prop
  init : Nat
  final : Nat
  semantics : Local d a u sc inv openInv
  code : Steps body u sc d a (prices u.n c deg (R u.n)) init final
  endpoints : init+final ≤ PortAdaptive.factor c deg u.n * u.n^2

variable {c deg : Nat} {R : Nat → Nat}

def package (h : Body body u sc c deg R) (legal : u.Legal) :
    PortDriverLink.LocalBody body u sc (PortDriverLink.Unit (2000000*c) deg R u.n) where
  S := h.S
  J := h.J
  d := install h.d h.a u.n c deg (R u.n)
  inv := h.inv
  init := h.init
  final := h.final
  semantic := bridge h.semantics legal c deg R
  instructions := replay h.code
  overhead := by
    rw [←PortAdaptive.price_eq]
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

theorem compiled (h : Uniform body c deg R) :
    PortDriverLink.UniformBody body (2000000*c) deg R := by
  intro F P _ _ _ _ _ _ _ _ _ _ u sc legal even
  obtain ⟨impl⟩ := h F P u sc legal even
  exact ⟨package impl legal⟩

#print axioms phase
#print axioms replay
#print axioms compiled
end PortMicro
