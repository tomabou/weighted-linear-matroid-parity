import PortEpochMachine

/-! No search epoch is spent on a release or an immediate re-hit. The
only extra budget compared to the primary ledger is one bounded
supplement per accepted augmentation, including the outstanding one at
the first cross-root collision. The odd and rank-two path does not use
natural-number subtraction by four. -/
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


theorem periods {m P S : Nat} (even : m%2=0) (big : 4≤m) (cap : S≤P) :
    P+(P+S)+((m-4)/2)*(P+S)+P ≤ m*P := by
  have fee := Nat.mul_le_mul_left ((m-4)/2) (show P+S≤2*P by omega)
  rw [←Nat.mul_assoc] at fee
  have main := congrArg (fun j => j*P) (show (m-4)/2*2+4=m by omega)
  simp only [Nat.add_mul] at main
  omega

theorem Engine.finish (legal : u.Legal) (even : u.m%2=0) (large : 4≤u.m)
    (hc : threshold a extra≤fuel)
    (h : Engine a price reject ret middle gap tail sc u fuel deg extra)
    {i : Nat} (ok : Account u.n v)
    (lead : Segment (step (body a price reject ret middle gap tail) sc u) x y i)
    (budget : i≤period a fuel deg u.n+cost (spent u.n v) (tariff a fuel deg u.n))
    (ready : h.inside (u.m-4) v y) :
    ∃ j o, ParitySquare.Walk (step (body a price reject ret middle gap tail) sc u) x j o ∧
      u.right o ∧ j≤u.m*period a fuel deg u.n+3*(u.m/2)+5*u.g+3 := by
  have hn := Nat.lt_of_lt_of_le legal.1 legal.2.1
  obtain ⟨w,j,g,cap,q⟩ := h.rest legal ok ready (Nat.lt_succ_self _)
  obtain ⟨z,l,e,lim,b⟩ := h.phases legal q (by omega)
  obtain ⟨m,o,wlk,right,ex⟩ := PortTrueExit.finish tail fuel deg legal even (h.stop z b)
  have pair : cost (spent u.n v) (tariff a fuel deg u.n) +
      cost (diff (ceiling u.n) (spent u.n v)) (tariff a fuel deg u.n) ≤ period a fuel deg u.n :=
    booked (ok.spentBound hn) (tariff a fuel deg u.n)
  have budgetAll := periods even large (periodCap hn hc deg)
  exact ⟨_,_,chain (join (join lead g) e) wlk,right,by omega⟩

#print axioms periods
#print axioms Engine.finish
end PortEpoch
