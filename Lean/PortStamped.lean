import PortRelease
import PortChartSeeded

/-!
Integrated solver boundary with *both* physical ends implemented. One
program contains the original odd/rank-two branches, the first weighted
exchange, matrix and endpoint placement, reserved status flags, queue
room, shared pivot and store code, and the decoder handoff. Only the
interior search is left. The terminal part of its obligation is a local
certificate and flags, not a replay of an output routine.
-/
namespace PortStamped
open Lean.Grind PortBill PortPrefix PortResidual
open RollKernel (Recipe)
open TensorBlocks (Table)
open PortChart (Job Cmd Seeded readyBody fromResume UniformPrice stamp queueBase)
open PortPivot (phase2)
open PortDispatchSteps (Transition)
open PortRelease (Archive Ready)
open ParityCode ParityRectRun

variable {k : Nat} {a : Recipe .rect (2*k) (4*k+1)} {price : Cmd}
  {reject ret c deg C : Nat} {middle gap tail : Program}

def debit (t : Table) (price : Cmd) := PortChart.seq price (stamp t)

def front (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) (reject : Nat) (middle : Program) :=
  PortWeighted.front a (debit a.tab price) reject middle

def back (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) (reject ret : Nat)
    (middle gap tail : Program) :=
  PortRelease.back a ret (front a price reject middle) gap tail

def body (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) (reject ret : Nat)
    (middle gap tail : Program) :=
  PortDispatchLedger.body a ret (front a price reject middle) (back a price reject ret middle gap tail)

theorem first (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) (reject ret : Nat)
    (middle gap tail : Program) :
    ∃ suffix, body a price reject ret middle gap tail=readyBody a.tab (debit a.tab price) ++ suffix :=
  PortWeighted.placed a (debit a.tab price) reject ret middle (back a price reject ret middle gap tail)

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P}

structure Start (t : Table) (price : Cmd) (D : Job F P) (x : Ctrl F P) : Prop where
  state : PortWeighted.Started t (debit t price) D x
  archive : Archive t D.u D.d (phase2 D.u D.d).B x
  queue : queueBase t D.u+2*D.N≤x.index (StencilPort.header t+1)
  empty : x.result=[]

theorem start {t : Table} {D : Job F P} {x : Ctrl F P} (ht : D.header=StencilPort.header t)
    (pc : x.pc=PortChart.addr (readyBody t (debit t price))) (p : Seeded t D x) :
    Start t price D x := by
  have stored := PortWeighted.started pc p.fresh
  have e : x.index (StencilPort.header t+1)=D.base := p.fresh.base
  exact ⟨stored,⟨p.manifest,p.status,by rw [e];exact D.archived ht⟩,
    by rw [e];exact D.queueRoom ht,
    p.fresh.result.trans D.start.start.mem.frame.empty⟩

structure Interior (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) (reject ret : Nat)
    (middle gap tail : Program) (sc : Scalars P) (u : Input F P) (c deg : Nat) where
  boundary : Nat → Ctrl F P → Prop
  inside : Nat → Book F P → Ctrl F P → Prop
  enter : ∀ r x, boundary (r+2) x → ∃ v, Certified u.m u.n v ∧ inside r v x
  advance : ∀ r v x, Certified u.m u.n v → inside r v x →
    ∃ w, Certified u.m u.n w ∧ Extends v w ∧
      ((size v<size w ∧ Transition a ret (front a price reject middle)
        (back a price reject ret middle gap tail) sc u c deg v w
        (diff (spent u.n w) (spent u.n v)) x (inside r w)) ∨
      Transition a ret (front a price reject middle) (back a price reject ret middle gap tail)
        sc u c deg v w (diff (tab u.n w) (spent u.n v)) x (boundary r))
  stop : ∀ x, boundary 0 x → Ready a ret (front a price reject middle) gap sc u x

def Interior.search (h : Interior a price reject ret middle gap tail sc u c deg)
    (l : u.Legal) :
    Search a ret (front a price reject middle) (back a price reject ret middle gap tail) sc u c deg :=
  ⟨h.boundary,h.inside,h.enter,h.advance,fun x hx => PortRelease.run tail c deg l (h.stop x hx)⟩

def Host (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) (reject ret : Nat)
    (middle gap tail : Program) (c deg : Nat) : Prop :=
  ∀ (F P : Type) [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    (D : Job F P) (x : Ctrl F P), D.reserve=RollRoute.reserve a.tab →
      D.header=StencilPort.header a.tab → Start a.tab price D x →
      ∃ h : Interior a price reject ret middle gap tail D.sc D.u c deg,
        h.boundary (D.u.m-2) x

theorem large (pass : UniformPrice price C) (host : Host a price reject ret middle gap tail c deg)
    (sc : Scalars P) (legal : u.Legal) (even : u.m%2=0) (big : 4≤u.m) :
    ∃ i j o, ParitySquare.Walk (PortController.step (body a price reject ret middle gap tail) sc u)
        u.start (j+i) o ∧ u.right o ∧
      i ≤ (C+3220)*(u.m*(64*u.n)*(64*u.n)) ∧
      j ≤ u.m*period a c deg u.n+3*(u.m/2)+5*u.g+3 := by
  obtain ⟨suffix,eq⟩ := first a price reject ret middle gap tail
  obtain ⟨_,h,y,i,p,lim,pc,b⟩ := PortChart.fullSeeded a.tab price C suffix sc legal even big pass
  unfold debit at eq
  rw [←eq] at p
  obtain ⟨interior,assertion⟩ :=
    host F P (fromResume a.tab h legal even) y rfl rfl (start rfl pc b)
  obtain ⟨j,o,q,ok,time⟩ := (interior.search legal).exit legal even assertion
  exact ⟨i,j,o,chain p q,ok,lim,time⟩

def Implementation (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) : Prop :=
  ∃ (reject ret : Nat) (middle gap tail : Program) (c deg : Nat),
    Host a price reject ret middle gap tail c deg

theorem precision (hk : 0<k) (pass : UniformPrice price C)
    (host : Host a price reject ret middle gap tail c deg) :
    ∃ A : Nat, 0<A ∧
      ∀ (F P : Type) [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
        [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
        (sc : Scalars P) (u : Input F P), u.Legal →
        FiveMachine.Solved (PortController.program (body a price reject ret middle gap tail)) k A sc u := by
  obtain ⟨A,_,bound⟩ := PortWeightedCost.exponent a hk C c deg
  refine ⟨2*(A+220),by omega,?_⟩
  intro F P _ _ _ _ _ _ _ _ _ _ sc u legal
  by_cases easy : u.m%2=1 ∨ u.m=2
  · obtain ⟨suffix,eq⟩ := first a price reject ret middle gap tail
    rw [eq]
    exact PortChart.startSmall a.tab (debit a.tab price) suffix sc k A legal easy
  obtain ⟨i,j,o,w,right,lead,last⟩ :=
    large pass host sc legal (by omega) (by have := legal.1;omega)
  have time := bound u.m u.n u.g i j legal.1 legal.2.1 (by unfold Input.n;omega) lead last
  exact ⟨_,_,FiveMachine.run_iff.mpr ⟨w,Nat.le_refl _⟩,right,
    Nat.le_trans time (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega : A≤2*(A+220))) _))⟩

theorem target (pass : UniformPrice price C)
    (impl : ∀ k,0<k → ∃ a : Recipe .rect (2*k) (4*k+1), Implementation a price) :
    FiveMachine.Goal := by
  intro k hk
  obtain ⟨b,r,t,g,q,bk,i,j,h⟩ := impl k hk
  obtain ⟨A,pos,solved⟩ := precision hk pass h
  exact ⟨_,A,pos,fun F P _ _ _ _ _ _ _ _ _ _ sc u legal _ => solved F P sc u legal⟩

#print axioms start
#print axioms Interior.search
#print axioms large
#print axioms precision
#print axioms target
end PortStamped
