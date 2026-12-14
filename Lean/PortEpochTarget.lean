import PortEpochStart
import PortEpochEnd

/-! Conditional reduction from a **local**, same-book residual. For the
forward phase up to the first true different-root hit, even this local
hypothesis is not needed. No exact 5/2 claim: the output is the full
epsilon family. -/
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

open PortStrips (linked Found)
open PortAtlas (Cycle)
open PortRoster (Roster)
open FiveStore (Store)
open PortChart.PriceBank (program)

def Post (a : Recipe .rect (2*K) (4*K+1)) (price : Cmd) (reject ret cross : Nat)
    (right gap tail : Program) (fuel deg extra : Nat) :=
  ∀ (F P : Type) [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    (D : Job F P) (z y : Ctrl F P) (prior : PortRosterBootPC.Ready a.tab price D z)
    (b : Cycle F P) (out : Store F) (r : Roster) (l m : Nat), D.reserve=RollRoute.reserve a.tab →
    D.header=header a.tab → Found prior b out y r l m cross →
    ∃ h : Engine a price reject ret (linked a price cross right)
        gap tail D.sc D.u fuel deg extra, h.inside (D.u.m-4) b.ledger y


theorem solve (pass : UniformPrice price C) (wide : 128≤header a.tab)
    (hc : threshold a extra≤fuel)
    (next : Post a price reject ret cross right gap tail fuel deg extra)
    (sc : Scalars P) (legal : u.Legal) (even : u.m%2=0) (big : 4≤u.m) :
    ∃ i j o, ParitySquare.Walk (step (body a price reject ret (linked a price cross right) gap tail)
      sc u) u.start (j+i) o ∧ u.right o ∧
      i ≤ (C+3220)*(u.m*(64*u.n)*(64*u.n)) ∧
      j ≤ u.m*period a fuel deg u.n+3*(u.m/2)+5*u.g+3 := by
  obtain ⟨suffix,eq⟩ := PortTracked.first a price reject ret (linked a price cross right) gap tail
  obtain ⟨_,h,y,i,p,lim,pc,b⟩ := fullTracked a.tab price C suffix sc legal even big pass
  unfold PortTracked.debit at eq
  rw [←eq] at p
  let D := fromResume a.tab h legal even
  have st : PortTracked.Start a.tab price D y := PortTracked.start rfl pc b
  have checks : PortStrips.threshold a≤fuel :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) hc)
  obtain ⟨w,z,prior,b₁,out,r,l,m,j,g,time,ready⟩ :=
    first a reject ret cross right gap tail rfl wide checks deg st
  obtain ⟨inside,go⟩ := next F P D w z prior b₁ out r l m rfl rfl ready
  have ok := Account.ofCertified legal.1 legal.2.1 ready.toNode.valid
  obtain ⟨k,o,q,right,money⟩ := Engine.finish legal even big hc inside ok g time go
  exact ⟨i,k,o,chain p q,right,lim,money⟩

theorem precision (hk : 0<K) (pass : UniformPrice price C) (wide : 128≤header a.tab) (hc : threshold a extra≤fuel)
    (next : Post a price reject ret cross right gap tail fuel deg extra) :
    ∃ A : Nat, 0<A ∧
      ∀ (F P : Type) [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
        [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
        (sc : Scalars P) (u : Input F P), u.Legal →
        FiveMachine.Solved (PortController.program
          (body a price reject ret (linked a price cross right) gap tail)) K A sc u := by
  obtain ⟨A,_,bound⟩ := PortWeightedCost.exponent a hk C fuel deg
  refine ⟨2*(A+220),by omega,?_⟩
  intro F P _ _ _ _ _ _ _ _ _ _ sc u legal
  by_cases easy : u.m%2=1 ∨ u.m=2
  · obtain ⟨suffix,eq⟩ := PortTracked.first a price reject ret (linked a price cross right) gap tail
    rw [eq]
    exact startSmall a.tab (PortTracked.debit a.tab price) suffix sc K A legal easy
  obtain ⟨i,j,o,w,right,lead,last⟩ :=
    solve pass wide hc next sc legal (by omega) (by have := legal.1;omega)
  have time := bound u.m u.n u.g i j legal.1 legal.2.1 (by unfold Input.n;omega) lead last
  exact ⟨_,_,FiveMachine.run_iff.mpr ⟨w,Nat.le_refl _⟩,right,
    Nat.le_trans time (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega : A≤2*(A+220))) _))⟩


theorem target (impl : ∀ k, 0<k → ∃ (a : Recipe .rect (2*k) (4*k+1)) (reject ret cross : Nat)
    (right gap tail : Program) (fuel deg extra : Nat), 128≤header a.tab ∧ threshold a extra≤fuel ∧
    Post a program reject ret cross right gap tail fuel deg extra) : FiveMachine.Goal := by
  intro k hk
  obtain ⟨a,r,t,e,b,g,l,c,d,X,wide,cap,p⟩ := impl k hk
  obtain ⟨A,pos,solved⟩ := precision hk PriceBank.uniform wide cap p
  exact ⟨_,A,pos,fun F P _ _ _ _ _ _ _ _ _ _ sc u legal _ => solved F P sc u legal⟩

#print axioms solve
#print axioms precision
#print axioms target
end PortEpoch
