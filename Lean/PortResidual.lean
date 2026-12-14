import PortDispatchBridge

/-!
Residual search after a concrete first augmentation. In contrast with
PortMicro.Steps, there is no boot assumption at PC32 and no obligation
to synthesize a fictitious first phase. A branch is paid by the *actual*
book increment and the seven-way decoder. All fuel and all iteration
bounds follow from these local clauses. No action gets a phase-specific
fuel input or returned runtime. No optimality or answer is postulated.
-/
namespace PortResidual
open Lean.Grind PortBill PortPrefix PortDispatchLedger PortDispatchSteps PortFuel
open RollKernel (Recipe)
open PhaseMachine (Bill)
open ParityCode ParityRectRun
open ParitySquare (Walk)
open PortController (step selected join)
open PortDriverLink (ExitShape)

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] {k : Nat}

def tariff (a : Recipe .rect (2*k) (4*k+1)) (c deg n : Nat) :=
  prices n (total a c) deg (kernel a n)
def period (a : Recipe .rect (2*k) (4*k+1)) (c deg n : Nat) :=
  cost (ceiling n) (tariff a c deg n)

def Accepted (sc : Scalars P) (u : Input F P) (x : Ctrl F P) : Prop :=
  ∃ (J : Type) (z : TerminalOddCheck.Data Nat Nat F P J),
    TerminalOddCheck.accept (SinglePortStart.augmented u) u.rows
      (SinglePortStart.ordinary u ++ SinglePortStart.units u) (SinglePortStart.fullCost u sc)
      (selected u x.field) z=true

structure Search (a : Recipe .rect (2*k) (4*k+1)) (ret : Nat) (front back : Program)
    (sc : Scalars P) (u : Input F P) (c deg : Nat) where
  boundary : Nat → Ctrl F P → Prop
  inside : Nat → Book F P → Ctrl F P → Prop
  enter : ∀ r x, boundary (r+2) x → ∃ v, Certified u.m u.n v ∧ inside r v x
  advance : ∀ r v x, Certified u.m u.n v → inside r v x →
    ∃ w, Certified u.m u.n w ∧ Extends v w ∧
      ((size v<size w ∧ Transition a ret front back sc u c deg v w
        (diff (spent u.n w) (spent u.n v)) x (inside r w)) ∨
      Transition a ret front back sc u c deg v w (diff (tab u.n w) (spent u.n v)) x (boundary r))
  finish : ∀ x, boundary 0 x →
    ∃ y j, Segment (step (body a ret front back) sc u) x y j ∧ j≤period a c deg u.n ∧
      ExitShape u y ∧ Accepted sc u y

variable {a : Recipe .rect (2*k) (4*k+1)} {ret c deg : Nat} {front back : Program}
  {sc : Scalars P} {u : Input F P} {v : Book F P} {x : Ctrl F P}
  (h : Search a ret front back sc u c deg)

theorem monotone {b b' : Bill} (le : b.LE b') (p : Bill) : cost b p≤cost b' p :=
  Bill.mono le p.scan p.factors p.rebuilds p.index

theorem Search.rest (legal : u.Legal) {r i : Nat} (cert : Certified u.m u.n v)
    (inside : h.inside r v x) (room : (diff (ceiling u.n) (spent u.n v)).scan<i) :
    ∃ y j, Segment (step (body a ret front back) sc u) x y j ∧
      j≤cost (diff (ceiling u.n) (spent u.n v)) (tariff a c deg u.n) ∧ h.boundary r y := by
  have hn := Nat.lt_of_lt_of_le legal.1 legal.2.1
  induction i generalizing v x with
  | zero => omega
  | succ i ih =>
    obtain ⟨w,ok,ext,next⟩ := h.advance r v x cert inside
    rcases next with ⟨strict,move⟩ | move
    · obtain ⟨z,j,lead,cap,inside'⟩ := move.realize hn ok ext (Or.inl rfl)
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
    obtain ⟨y,l,tail,cap,done⟩ := move.realize hn ok ext (Or.inr rfl)
    exact ⟨y,l,tail,Nat.le_trans cap
      (monotone (last (bounded legal.1 legal.2.1 ok)) (tariff a c deg u.n)),done⟩

theorem Search.phase (legal : u.Legal) {r : Nat} (ready : h.boundary (r+2) x) :
    ∃ y j, Segment (step (body a ret front back) sc u) x y j ∧
      j≤period a c deg u.n ∧ h.boundary r y := by
  obtain ⟨_,cert,inside⟩ := h.enter r x ready
  obtain ⟨y,j,e,l,b⟩ := h.rest legal cert inside (Nat.lt_succ_self _)
  exact ⟨y,j,e,Nat.le_trans l (monotone (avail _ _) _),b⟩

theorem Search.phases (legal : u.Legal) {r : Nat} (ready : h.boundary r x) (even : r%2=0) :
    ∃ y j, Segment (step (body a ret front back) sc u) x y j ∧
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

variable [LT P] [Std.LawfulOrderLT P]

theorem Search.exit (legal : u.Legal) (even : u.m%2=0)
    (ready : h.boundary (u.m-2) x) :
    ∃ j o, Walk (step (body a ret front back) sc u) x j o ∧ u.right o ∧
      j ≤ u.m*period a c deg u.n + 3*(u.m/2)+5*u.g+3 := by
  obtain ⟨z,i,e,lim,b⟩ := h.phases legal ready (by omega)
  obtain ⟨y,l,tail,ex,endPC,J,data,ok⟩ := h.finish z b
  have opt := TerminalOddCheck.sound _ _ _ _ _ _ ok
  have right := SinglePortStart.finish u sc even opt
  rw [PortController.selectedDecode sc (SinglePortStart.project u sc even opt)] at right
  obtain ⟨t,size,emit⟩ := PortController.scans (body a ret front back) sc (u:=u) (x:=y) _
    endPC.pc endPC.count endPC.zero endPC.width endPC.empty
  refine ⟨_,_,chain (join e tail) emit,right,?_⟩
  have stepLimit := Nat.mul_le_mul_right (period a c deg u.n)
    (show (u.m-2)/2+1≤u.m by have := legal.1;omega)
  rw [Nat.succ_mul] at stepLimit
  omega

#print axioms Search.rest
#print axioms Search.phase
#print axioms Search.phases
#print axioms Search.exit
end PortResidual
