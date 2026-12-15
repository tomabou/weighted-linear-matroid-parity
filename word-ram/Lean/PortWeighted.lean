import PortWeightedCost
import PortChartReach
import PortPivotSteps

/-!
One actual machine: original startup and small cases → priced chart →
physical buffer → residual search → checked pivot producer → shared
seven-way dispatcher → original terminal scan. The host search between
these proven segments is the remaining local construction. The front
and back instruction lists and prices may depend on precision, never
on dimensions or on field or weight values. The first mN² chart pass
is charged once, separately from the subsequent transcript tariffs.
-/
namespace PortWeighted
open Lean.Grind PortBill PortPrefix PortResidual
open RollKernel (Recipe)
open TensorBlocks (Table)
open PortChart (Job Cmd Fresh SignedPass readyBody fromResume UniformPrice tape)
open PortPivot (phase2 Resume)
open SinglePortStart (ordinary units)
open ParityCode ParityRectRun

variable {k : Nat} {a : Recipe .rect (2*k) (4*k+1)} {price : Cmd}
  {reject ret c deg C : Nat} {middle back : Program}

def pre (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) (middle : Program) :=
  readyBody a.tab price ++ middle

def front (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) (reject : Nat) (middle : Program) :=
  PortPivotProducer.front a.tab reject (pre a price middle)

def body (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) (reject ret : Nat)
    (middle back : Program) :=
  PortDispatchLedger.body a ret (front a price reject middle) back

theorem placed (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) (reject ret : Nat)
    (middle back : Program) :
    ∃ suffix, body a price reject ret middle back=readyBody a.tab price ++ suffix := by
  simp only [body,PortDispatchLedger.body,PortStencilPortal.wrap,front,PortPivotProducer.front,
    PortPivotGuard.extend,PortPivotGuard.test,pre,List.append_assoc]
  exact ⟨_,rfl⟩

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

structure Started (t : Table) (price : Cmd) (D : Job F P) (y : Ctrl F P) : Prop where
  pc : y.pc=PortChart.addr (readyBody t price)
  fresh : Fresh t D y
  buffer : StencilRelink.Buffer t (FiveStore.initial (phase2 D.u D.d).M)
    (physical D.u.n) (FiveBound.width D.u.n) (StencilStartup.directory t D.u.n) (tape y)
  saved : Certified D.u.m D.u.n (PortBufferStart.blank (P:=P) (phase2 D.u D.d).M)
  defect : ParityDefect.defect (phase2 D.u D.d).B (ordinary D.u ++ units D.u) + 2 = D.u.m
  independent : ∀ i j, (PortPivot.cutFreeSearch D.u D.sc D.x D.d).role i = .plus →
    (PortPivot.cutFreeSearch D.u D.sc D.x D.d).role j = .plus →
    ¬ (PortPivot.resumeGraph D.u D.sc D.x D.d).edge i j

theorem started {t : Table} {D : Job F P} {y : Ctrl F P}
    (pc : y.pc=PortChart.addr (readyBody t price)) (fresh : Fresh t D y) :
    Started t price D y := by
  have facts := PortPivot.restart_sound D.even D.win D.stamped
  exact ⟨pc,fresh,⟨fresh.live,fresh.indexed,fresh.ptr,FiveBound.width_pos D.positive⟩,
    PortBufferStart.certified _ _ _,facts.2.1,facts.2.2⟩

def Local (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) (reject ret : Nat)
    (middle back : Program) (c deg : Nat) (D : Job F P) (y : Ctrl F P) : Prop :=
  ∃ h : Search a ret (front a price reject middle) back D.sc D.u c deg,
    h.boundary (D.u.m-2) y

def Host (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) (reject ret : Nat)
    (middle back : Program) (c deg : Nat) : Prop :=
  ∀ (F P : Type) [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    (D : Job F P) (y : Ctrl F P), D.reserve=RollRoute.reserve a.tab →
      D.header=StencilPort.header a.tab → Started a.tab price D y →
      Local a price reject ret middle back c deg D y

theorem large (pass : UniformPrice price C) (host : Host a price reject ret middle back c deg)
    {u : Input F P} (sc : Scalars P) (legal : u.Legal) (even : u.m%2=0) (large : 4≤u.m) :
    ∃ i j o, ParitySquare.Walk (PortController.step (body a price reject ret middle back) sc u)
        u.start (j+i) o ∧ u.right o ∧
      i ≤ (C+3220)*(u.m*(64*u.n)*(64*u.n)) ∧
      j ≤ u.m*period a c deg u.n+3*(u.m/2)+5*u.g+3 := by
  obtain ⟨suffix,eq⟩ := placed a price reject ret middle back
  obtain ⟨_,h,y,i,p,lim,pc,b⟩ := PortChart.fullStart a.tab price C suffix sc legal even large pass
  rw [←eq] at p
  obtain ⟨search,assertion⟩ :=
    host F P (fromResume a.tab h legal even) y rfl rfl (started pc b)
  obtain ⟨j,o,q,ok,time⟩ := search.exit legal even assertion
  exact ⟨i,j,o,chain p q,ok,lim,time⟩

def Implementation (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) : Prop :=
  ∃ (reject ret : Nat) (middle back : Program) (c deg : Nat), Host a price reject ret middle back c deg

theorem precision (hk : 0<k) (pass : UniformPrice price C)
    (host : Host a price reject ret middle back c deg) :
    ∃ A : Nat, 0<A ∧
      ∀ (F P : Type) [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
        [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
        (sc : Scalars P) (u : Input F P), u.Legal →
        FiveMachine.Solved (PortController.program (body a price reject ret middle back)) k A sc u := by
  obtain ⟨A,_,bound⟩ := PortWeightedCost.exponent a hk C c deg
  refine ⟨2*(A+220),by omega,?_⟩
  intro F P _ _ _ _ _ _ _ _ _ _ sc u legal
  by_cases easy : u.m%2=1 ∨ u.m=2
  · obtain ⟨suffix,eq⟩ := placed a price reject ret middle back
    rw [eq]
    exact PortChart.startSmall a.tab price suffix sc k A legal easy
  obtain ⟨i,j,o,w,right,lead,tail⟩ :=
    large pass host sc legal (by omega) (by have := legal.1;omega)
  have time := bound u.m u.n u.g i j legal.1 legal.2.1 (by unfold Input.n;omega) lead tail
  exact ⟨_,_,FiveMachine.run_iff.mpr ⟨w,Nat.le_refl _⟩,right,
    Nat.le_trans time (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega : A≤2*(A+220))) _))⟩

theorem target (pass : UniformPrice price C)
    (impl : ∀ k,0<k → ∃ a : Recipe .rect (2*k) (4*k+1), Implementation a price) :
    FiveMachine.Goal := by
  intro k hk
  obtain ⟨b,r,t,g,q,i,j,h⟩ := impl k hk
  obtain ⟨A,pos,solved⟩ := precision hk pass h
  exact ⟨_,A,pos,fun F P _ _ _ _ _ _ _ _ _ _ sc u legal _ => solved F P sc u legal⟩

#print axioms placed
#print axioms started
#print axioms large
#print axioms precision
#print axioms target
end PortWeighted
