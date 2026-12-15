import PortCombined
import PortChartTracked
import PortPriceBankUniform

/-!
Typed slot-map version of PortCombined. One progress and amortization proof over arbitrary interleavings of
ordinary billed updates and whole queued pivot series. The latter
synthesize their own transcript, width reset counts, prefix growth,
and fresh ticket reservations; there is no separately asserted series
runtime, certified post-book, or bound on the number of local rounds.
-/
namespace PortTracked
open Lean.Grind PortBill PortPrefix PortResidual
open RollKernel (Recipe)
open TensorBlocks (Table)
open PortChart (Job Cmd Seeded readyBody fromResume UniformPrice stamp queueBase)
open PortPivot (phase2)
open PortRoute (Route)
open PortTrueExit (Ready)
open PortRelease (Archive)
open PortController (step join)
open PortFuel
open ParityCode ParityRectRun

variable {k : Nat} {a : Recipe .rect (2*k) (4*k+1)} {price : Cmd}
  {reject ret c deg C : Nat} {middle gap tail : Program}

def debit (t : Table) (price : Cmd) := PortChart.seq (PortChart.seq price (stamp t)) (PortChart.slots t)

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
  tracks : PortChart.Tracks t D.u (PortChart.initialLabels D.u (phase2 D.u D.d).B) x
  space : PortChart.extent t D.u ≤ x.index (StencilPort.header t+1)

theorem start {t : Table} {D : Job F P} {x : Ctrl F P} (ht : D.header=StencilPort.header t)
    (pc : x.pc=PortChart.addr (readyBody t (debit t price))) (q : PortChart.Tracked t D x) :
    Start t price D x := by
  have p := q.seeded
  have stored := PortWeighted.started pc p.fresh
  have e : x.index (StencilPort.header t+1)=D.base := p.fresh.base
  exact ⟨stored,⟨p.manifest,p.status,by rw [e];exact D.archived ht⟩,
    by rw [e];exact D.queueRoom ht,
    p.fresh.result.trans D.start.start.mem.frame.empty,q.points,
    by rw [e];exact D.extentRoom ht⟩

structure Interior (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) (reject ret : Nat)
    (middle gap tail : Program) (sc : Scalars P) (u : Input F P) (c deg : Nat) where
  boundary : Nat → Ctrl F P → Prop
  inside : Nat → Book F P → Ctrl F P → Prop
  enter : ∀ r x, boundary (r+2) x → ∃ v, Certified u.m u.n v ∧ inside r v x
  advance : ∀ r v x, Certified u.m u.n v → inside r v x →
    ∃ w,
      ((size v<size w ∧ Route a ret (front a price reject middle)
        (back a price reject ret middle gap tail) sc u c deg v w
        (diff (spent u.n w) (spent u.n v)) x (inside r w)) ∨
      Route a ret (front a price reject middle) (back a price reject ret middle gap tail)
        sc u c deg v w (diff (tab u.n w) (spent u.n v)) x (boundary r))
  stop : ∀ x, boundary 0 x → Ready a ret (front a price reject middle) gap sc u x


variable {x : Ctrl F P} {v : Book F P} (h : Interior a price reject ret middle gap tail sc u c deg)

omit [LT P] [Std.LawfulOrderLT P] in
theorem Interior.rest (legal : u.Legal) {r i : Nat} (cert : Certified u.m u.n v)
    (inside : h.inside r v x) (room : (diff (ceiling u.n) (spent u.n v)).scan<i) :
    ∃ y j, Segment (step (body a price reject ret middle gap tail) sc u) x y j ∧
      j≤cost (diff (ceiling u.n) (spent u.n v)) (tariff a c deg u.n) ∧ h.boundary r y := by
  have hn := Nat.lt_of_lt_of_le legal.1 legal.2.1
  induction i generalizing v x with
  | zero => omega
  | succ i ih =>
    obtain ⟨w,next⟩ := h.advance r v x cert inside
    rcases next with ⟨strict,move⟩ | move
    · obtain ⟨ok,ext,z,j,lead,cap,inside'⟩ := move.realize hn (Or.inl rfl) (Or.inl strict)
      have grow := progress hn cert ok ext
      have full := spent_bound legal.1 legal.2.1 ok
      have more : (diff (ceiling u.n) (spent u.n w)).scan<i := by
        have b := full.1
        have stepUp := grow.2 strict
        simp only [diff] at room ⊢
        omega
      obtain ⟨y,l,tail,small,done⟩ := ih ok inside' more
      have paid := monotone (carry grow.1 full) (tariff a c deg u.n)
      rw [PortMicro.additive] at paid
      exact ⟨y,_,join lead tail,Nat.le_trans (by rw [Nat.add_comm];exact Nat.add_le_add cap small)
        paid,done⟩
    obtain ⟨ok,_,y,l,tail,cap,done⟩ := move.realize hn (Or.inr rfl) (Or.inr rfl)
    exact ⟨y,l,tail,Nat.le_trans cap
      (monotone (last (bounded legal.1 legal.2.1 ok)) (tariff a c deg u.n)),done⟩

omit [LT P] [Std.LawfulOrderLT P] in
theorem Interior.phase (legal : u.Legal) {r : Nat} (ready : h.boundary (r+2) x) :
    ∃ y j, Segment (step (body a price reject ret middle gap tail) sc u) x y j ∧
      j≤period a c deg u.n ∧ h.boundary r y := by
  obtain ⟨_,cert,inside⟩ := h.enter r x ready
  obtain ⟨y,j,e,l,b⟩ := h.rest legal cert inside (Nat.lt_succ_self _)
  exact ⟨y,j,e,Nat.le_trans l (monotone (avail _ _) _),b⟩

omit [LT P] [Std.LawfulOrderLT P] in
theorem Interior.phases (legal : u.Legal) {r : Nat} (ready : h.boundary r x) (even : r%2=0) :
    ∃ y j, Segment (step (body a price reject ret middle gap tail) sc u) x y j ∧
      j≤(r/2)*period a c deg u.n ∧ h.boundary 0 y := by
  induction r using Nat.strongRecOn generalizing x with
  | ind r ih =>
    match r with
    | 0 => exact ⟨x,0,.stay _,Nat.zero_le _,ready⟩
    | 1 => omega
    | r+2 =>
      obtain ⟨z,j,e,l,b⟩ := h.phase legal ready
      obtain ⟨y,t,f,m,p⟩ := ih r (by omega) b (by omega)
      refine ⟨y,_,join e f,?_,p⟩
      rw [show (r+2)/2=r/2+1 by omega,Nat.succ_mul]
      exact Nat.add_le_add m l


theorem Interior.exit (legal : u.Legal) (even : u.m%2=0)
    (ready : h.boundary (u.m-2) x) :
    ∃ j o, ParitySquare.Walk (step (body a price reject ret middle gap tail) sc u) x j o ∧ u.right o ∧
      j≤u.m*period a c deg u.n+3*(u.m/2)+5*u.g+3 := by
  obtain ⟨z,i,e,lim,b⟩ := h.phases legal ready (by omega)
  obtain ⟨j,o,w,right,ex⟩ := PortTrueExit.finish tail c deg legal even (h.stop z b)
  refine ⟨_,_,chain e w,right,?_⟩
  have cap := Nat.mul_le_mul_right (period a c deg u.n)
    (show (u.m-2)/2+1≤u.m by have := legal.1; omega)
  rw [Nat.succ_mul] at cap
  omega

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
  obtain ⟨_,h,y,i,p,lim,pc,b⟩ := PortChart.fullTracked a.tab price C suffix sc legal even big pass
  unfold debit at eq
  rw [←eq] at p
  obtain ⟨interior,assertion⟩ :=
    host F P (fromResume a.tab h legal even) y rfl rfl (start rfl pc b)
  obtain ⟨j,o,q,ok,time⟩ := interior.exit legal even assertion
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


theorem fromInterior 
    (impl : ∀ k,0<k → ∃ a : Recipe .rect (2*k) (4*k+1), Implementation a PortChart.PriceBank.program) :
    FiveMachine.Goal :=
  target PortChart.PriceBank.uniform impl

#print axioms fromInterior
#print axioms Interior.exit
#print axioms large
#print axioms precision
#print axioms target
end PortTracked

