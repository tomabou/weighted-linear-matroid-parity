import PortScanHost
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The same fixed program and transcript currency as PortTracked.
A transition may be external dispatch, the physical queue, or a
locally compiled in-line program falling through to its next site.
The last alternative retains the complete original-instruction Segment,
post-book certificate and exact same-book price, with no cost estimate
or postcondition asserted by the run-time program. -/
namespace PortNative
open Lean.Grind PortBill PortPrefix PortResidual
open RollKernel (Recipe)
open PortChart (Job Cmd)
open PortTracked (body front back)
open PortRoute (Route)
open PortTrueExit (Ready)
open PortController (step join)
open PortFuel
open ParityCode ParityRectRun
open PhaseMachine (Bill)
open PortRankLedger (Billed)
variable {k : Nat} {a : Recipe .rect (2*k) (4*k+1)} {price : Cmd}
  {reject ret c deg : Nat} {middle gap tail pre suffix : Program}
  {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {v w : Book F P}
  {bill : Bill} {start : Ctrl F P} {post : Ctrl F P→Prop}

inductive Step (a : Recipe .rect (2*k) (4*k+1)) (ret : Nat) (pre suffix : Program)
    (sc : Scalars P) (u : Input F P) (c deg : Nat) (v w : Book F P) (bill : Bill)
    (start : Ctrl F P) (post : Ctrl F P→Prop) : Prop where
  | shared (call : Route a ret pre suffix sc u c deg v w bill start post)
  | embedded {y : Ctrl F P} {j : Nat} (ok : Certified u.m u.n w) (ext : Extends v w)
      (run : Segment (step (PortDispatchLedger.body a ret pre suffix) sc u) start y j)
      (cap : j≤cost bill (tariff a c deg u.n)) (done : post y)

omit [LT P] [Std.LawfulOrderLT P] in
theorem Step.realize (s : Step a ret pre suffix sc u c deg v w bill start post)
    (hn : 0<u.n) (mode : Billed u.n v w bill)
    (work : size v<size w ∨ bill=diff (tab u.n w) (spent u.n v)) :
    Certified u.m u.n w ∧ Extends v w ∧
    ∃ y j, Segment (step (PortDispatchLedger.body a ret pre suffix) sc u) start y j ∧
      j≤cost bill (tariff a c deg u.n) ∧ post y := by
  cases s with
  | shared s => exact s.realize hn mode work
  | embedded ok ext run cap done => exact ⟨ok,ext,_,_,run,cap,done⟩

structure Interior (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) (reject ret : Nat)
    (middle gap tail : Program) (sc : Scalars P) (u : Input F P) (c deg : Nat) where
  boundary : Nat → Ctrl F P → Prop
  inside : Nat → Book F P → Ctrl F P → Prop
  enter : ∀ r x, boundary (r+2) x → ∃ v, Certified u.m u.n v ∧ inside r v x
  advance : ∀ r v x, Certified u.m u.n v → inside r v x →
    ∃ w,
      ((size v<size w ∧ Step a ret (front a price reject middle)
        (back a price reject ret middle gap tail) sc u c deg v w
        (diff (spent u.n w) (spent u.n v)) x (inside r w)) ∨
      Step a ret (front a price reject middle) (back a price reject ret middle gap tail)
        sc u c deg v w (diff (tab u.n w) (spent u.n v)) x (boundary r))
  stop : ∀ x, boundary 0 x → Ready a ret (front a price reject middle) gap sc u x


variable {x : Ctrl F P} (h : Interior a price reject ret middle gap tail sc u c deg)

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



def adapt (z : PortTracked.Interior a price reject ret middle gap tail sc u c deg) :
    Interior a price reject ret middle gap tail sc u c deg where
  boundary := z.boundary
  inside := z.inside
  enter := z.enter
  stop := z.stop
  advance r v x ok here := by
    obtain ⟨w,next⟩ := z.advance r v x ok here
    refine ⟨w,?_⟩
    rcases next with ⟨big,g⟩ | g
    · exact .inl ⟨big,.shared g⟩
    exact .inr (.shared g)

#print axioms Step.realize
#print axioms Interior.rest
#print axioms Interior.phases
#print axioms adapt
end PortNative
