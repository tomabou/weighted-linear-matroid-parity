import PortDispatchSteps

/-!
Refinement from the host search to one fixed instruction body containing
the seven-way dispatcher. The active boundary invariant, the old and new
books, certification, proper extension and billing mode are all recovered
from PortFuel.Local. Host code does not assume a phase simulation, a
store simulation, terminations of loops, or the rectangular rate.
-/
namespace PortDispatchBridge
open Lean.Grind PortBill PortPrefix PortStoreABI PortDispatchLedger PortDispatchSteps PortFuel
open RollKernel (Recipe)
open PhaseMachine (Bill)
open SinglePortDriver (Driver)
open ParityCode ParityRectRun
open PortController (step Entry selected)
open PortDriverLink (ExitShape)

variable {F P S J T : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P]
  {k : Nat}

structure Host (a : Recipe .rect (2*k) (4*k+1)) (ret : Nat) (front back : Program)
    (sc : Scalars P) (u : Input F P) (c deg : Nat)
    (d : Driver F P S J) (engine : Engine F P S T) (I : S → Prop) (K : S → T → Prop)
    (init final : Nat) where
  boundary : S → Ctrl F P → Prop
  inside : T → Ctrl F P → Prop
  boot : ∀ x, Entry sc u x →
    ∃ y j, Segment (step (body a ret front back) sc u) x y j ∧ j≤init ∧
      boundary (SinglePortDriver.start d u) y
  enter : ∀ s x, I s → boundary s x → 0<d.sources s → inside (engine.enter s) x
  next : ∀ s, I s → 0<d.sources s → ∀ t, K s t → Certified u.m u.n (engine.observe t) →
    ∀ x, inside t x → match engine.raw t with
    | .broken => True
    | .next v => Transition a ret front back sc u c deg (engine.observe t) (engine.observe v)
        (diff (spent u.n (engine.observe v)) (spent u.n (engine.observe t))) x (inside v)
    | .done r w => Transition a ret front back sc u c deg (engine.observe t) w
        (diff (tab u.n w) (spent u.n (engine.observe t))) x (boundary r)
  done : ∀ s x, I s → boundary s x → d.sources s=0 →
    ∃ y j, Segment (step (body a ret front back) sc u) x y j ∧ j≤final ∧
      ExitShape u y ∧ selected u y.field=d.basis s

variable {a : Recipe .rect (2*k) (4*k+1)} {ret c deg init final : Nat} {front back : Program}
  {sc : Scalars P} {u : Input F P} {d : Driver F P S J} {engine : Engine F P S T}
  {I : S → Prop} {K : S → T → Prop}

def steps (h : Host a ret front back sc u c deg d engine I K init final)
    (proof : Local d engine u sc I K) (legal : u.Legal) (even : u.m%2=0) :
    PortMicro.Steps (body a ret front back) u sc d engine
      (prices u.n (total a c) deg (kernel a u.n)) init final where
  atBoundary := fun s x => I s ∧ h.boundary s x
  inside := fun t x => (∃ s, I s ∧ 0<d.sources s ∧ K s t) ∧ h.inside t x
  boot := by
    intro x e
    obtain ⟨y,j,g,l,b⟩ := h.boot x e
    exact ⟨y,j,g,l,(proof.boot even).1,b⟩
  enter := by
    intro s x e pos
    exact ⟨⟨s,e.1,pos,proof.enter s e.1 pos⟩,h.enter s x e.1 e.2 pos⟩
  next := by
    rintro t x ⟨⟨s,hs,pos,good⟩,inside⟩
    have sem := proof.step s hs pos t good
    have code := h.next s hs pos t good (proof.checked s hs pos t good) x inside
    have hn := Nat.lt_of_lt_of_le legal.1 legal.2.1
    unfold PortFuel.op
    cases r : engine.raw t with
    | broken => trivial
    | next v =>
      rw [r] at sem code
      obtain ⟨hv,ext,_⟩ := sem
      obtain ⟨y,j,g,l,b⟩ := Transition.realize code hn
        (proof.checked s hs pos v hv) ext (Or.inl rfl)
      exact ⟨y,j,g,l,⟨s,hs,pos,hv⟩,b⟩
    | done t' w =>
      rw [r] at sem code
      obtain ⟨ht,_,ext,valid⟩ := sem
      obtain ⟨y,j,g,l,b⟩ := Transition.realize code hn valid ext (Or.inr rfl)
      exact ⟨y,j,g,l,ht,b⟩
  done := by
    intro s x e z
    exact h.done s x e.1 e.2 z

structure Search (a : Recipe .rect (2*k) (4*k+1)) (ret : Nat) (front back : Program)
    (sc : Scalars P) (u : Input F P) (c deg : Nat) where
  S : Type
  J : Type
  T : Type
  d : Driver F P S J
  engine : Engine F P S T
  I : S → Prop
  K : S → T → Prop
  init : Nat
  final : Nat
  proof : Local d engine u sc I K
  host : Host a ret front back sc u c deg d engine I K init final
  endpoints : init+final ≤ PortAdaptive.factor (total a c) deg u.n*u.n^2

def Search.compiled (h : Search a ret front back sc u c deg) (legal : u.Legal)
    (even : u.m%2=0) :
    PortMicro.Body (body a ret front back) u sc (total a c) deg (kernel a) where
  S := h.S
  J := h.J
  T := h.T
  d := h.d
  a := h.engine
  inv := h.I
  openInv := h.K
  init := h.init
  final := h.final
  semantics := h.proof
  code := steps h.host h.proof legal even
  endpoints := h.endpoints

def Uniform (a : Recipe .rect (2*k) (4*k+1)) (ret : Nat) (front back : Program)
    (c deg : Nat) : Prop :=
  ∀ (F P : Type) [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    (u : Input F P) (sc : Scalars P), u.Legal → u.m%2 = 0 →
      Nonempty (Search a ret front back sc u c deg)

theorem compile (h : Uniform a ret front back c deg) :
    PortMicro.Uniform (body a ret front back) (total a c) deg (kernel a) := by
  intro F P _ _ _ _ _ _ _ _ _ _ u sc legal even
  obtain ⟨g⟩ := h F P u sc legal even
  exact ⟨g.compiled legal even⟩

def Implementation (a : Recipe .rect (2*k) (4*k+1)) : Prop :=
  ∃ (ret : Nat) (front back : Program) (c deg : Nat), Uniform a ret front back c deg

theorem from_table (impl : ∀ k, 0<k →
    ∃ a : Recipe .rect (2*k) (4*k+1), Implementation a) : FiveMachine.Goal := by
  apply PortDriverLink.target
  intro j hj
  obtain ⟨b,r,f,g,i,l,h⟩ := impl j hj
  exact ⟨body b r f g,2000000*(total b i),l,StencilRepeat.coeff b 64,kernel b,
    fun _ hn => PortDispatchLedger.rate b hn,PortMicro.compiled (compile h)⟩

#print axioms steps
#print axioms Search.compiled
#print axioms compile
#print axioms from_table
end PortDispatchBridge
