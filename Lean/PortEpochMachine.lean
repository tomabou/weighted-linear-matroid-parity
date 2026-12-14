import PortEpochAccount

/-!
An epoch is opened only when two units of residual defect are consumed.
All intermediate calls, including release, re-hit, and every local round,
must strictly advance the same physical book. The last call may use the
one post-gauge reserve. Nothing in Engine bounds a whole run.
-/
namespace PortEpoch
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical Word
open PortBill (physical cost ceiling resetLimit)
open PortPrefix (Certified Extends Book spent diff size tab)

open PortTracked (body front back)
open PortController (step join)
open PortResidual (period tariff monotone)
open PortDispatchLedger (kernel)

open RollKernel (Recipe)
open TensorBlocks (Table)
open FiveBound (width)
open StencilPort (header)
open PortGauge.Trim (dualSupplement squareFee passFee)

set_option maxHeartbeats 2800000
set_option maxRecDepth 7500
set_option linter.unusedSectionVars false
variable {K fuel deg n extra reject ret : Nat} {a : Recipe .rect (2*K) (4*K+1)}

open PhaseMachine (Bill)
open PortBill (invoice visits)
open PortPrefix (sum_more resets_more)
open FiveStoreBudget (adds)
open FiveScanCost (total)
open FiveIndexCost (paths)
open ParityPrice (Lex)
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {v w : Book F P} {m : Nat}
  {D : Job F P} {x y z : Ctrl F P} {price : Cmd} {middle right gap tail : Program}
  {cross C : Nat}


structure Engine (a : Recipe .rect (2*K) (4*K+1)) (price : Cmd) (reject ret : Nat)
    (middle gap tail : Program) (sc : Scalars P) (u : Input F P) (fuel deg extra : Nat) where
  boundary : Nat → Ctrl F P → Prop
  inside : Nat → Book F P → Ctrl F P → Prop
  enter : ∀ r x, boundary (r+2) x → ∃ v, Account u.n v ∧ inside r v x
  advance : ∀ r v x, Account u.n v → inside r v x →
    ∃ w y j,
      Account u.n w ∧ Extends v w ∧
      Segment (step (body a price reject ret middle gap tail) sc u) x y j ∧
      ((size v<size w ∧
        j ≤ cost (diff (spent u.n w) (spent u.n v)) (tariff a fuel deg u.n) ∧ inside r w y) ∨
       (j ≤ cost (diff (tab u.n w) (spent u.n v)) (tariff a fuel deg u.n) +
          reserve a u.n fuel deg extra ∧ boundary r y))
  stop : ∀ x, boundary 0 x → PortTrueExit.Ready a ret (front a price reject middle) gap sc u x

variable (h : Engine a price reject ret middle gap tail sc u fuel deg extra)

theorem Engine.rest (legal : u.Legal) {r i : Nat} (cert : Account u.n v)
    (inside : h.inside r v x) (room : (diff (ceiling u.n) (spent u.n v)).scan<i) :
    ∃ y j, Segment (step (body a price reject ret middle gap tail) sc u) x y j ∧
      j≤cost (diff (ceiling u.n) (spent u.n v)) (tariff a fuel deg u.n)+
        reserve a u.n fuel deg extra ∧ h.boundary r y := by
  have hn := Nat.lt_of_lt_of_le legal.1 legal.2.1
  induction i generalizing v x with
  | zero => omega
  | succ i ih =>
    obtain ⟨w,z,j,ok,ext,lead,move⟩ := h.advance r v x cert inside
    rcases move with ⟨strict,cap,inside'⟩ | ⟨cap,done⟩
    · have grow := Account.progress hn cert ok ext
      have full := ok.spentBound hn
      have more : (diff (ceiling u.n) (spent u.n w)).scan<i := by
        have b := full.1
        have stepUp := grow.2 strict
        simp only [diff] at room ⊢
        omega
      obtain ⟨y,l,trail,small,done⟩ := ih ok inside' more
      have paid := monotone (PortPrefix.carry grow.1 full) (tariff a fuel deg u.n)
      rw [PortMicro.additive] at paid
      exact ⟨y,_,join lead trail,by omega,done⟩
    · exact ⟨z,j,lead,Nat.le_trans cap (Nat.add_le_add_right
        (monotone (PortPrefix.last (ok.bound hn)) (tariff a fuel deg u.n)) _),done⟩

theorem Engine.phase (legal : u.Legal) {r : Nat} (ready : h.boundary (r+2) x) :
    ∃ y j, Segment (step (body a price reject ret middle gap tail) sc u) x y j ∧
      j≤period a fuel deg u.n+reserve a u.n fuel deg extra ∧ h.boundary r y := by
  obtain ⟨_,cert,inside⟩ := h.enter r x ready
  obtain ⟨y,j,e,l,b⟩ := h.rest legal cert inside (Nat.lt_succ_self _)
  exact ⟨y,j,e,Nat.le_trans l (Nat.add_le_add_right (monotone (PortPrefix.avail _ _) _) _),b⟩

theorem Engine.phases (legal : u.Legal) {r : Nat} (ready : h.boundary r x) (even : r%2=0) :
    ∃ y j, Segment (step (body a price reject ret middle gap tail) sc u) x y j ∧
      j≤(r/2)*(period a fuel deg u.n+reserve a u.n fuel deg extra) ∧ h.boundary 0 y := by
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

#print axioms Engine.rest
#print axioms Engine.phases
end PortEpoch
