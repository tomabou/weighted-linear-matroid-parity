import PortEpochPages
import BoardEpochFirst

/-! The first path to a genuine cross-root collision is a closed
machine computation from the actual initialized input; no per-case
runtime hypothesis is passed to this theorem. -/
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

open PortStrips (linked Found suffixAt routeEq)
open PortAtlas (Cycle)
open PortLaneColdLaunch (cursor)
open PortZeroBill (log)

theorem recorded (a : Recipe .rect (2*K) (4*K+1)) (reject ret cross : Nat)
    (right gap tail : Program) (ht : D.header=header a.tab) (wide : 128≤header a.tab)
    (hc : PortStrips.threshold a≤fuel) (deg : Nat) (st : PortTracked.Start a.tab price D x) :
    ∃ (orig y : Ctrl F P) (prior : PortRosterBootPC.Ready a.tab price D orig)
      (b : Cycle F P) (out : FiveStore.Store F) (r : PortRoster.Roster) (l m n : Nat),
      Segment (step (body a price reject ret (linked a price cross right) gap tail)
        D.sc D.u) x y n ∧
      n ≤ period a fuel deg D.u.n+cost (spent D.u.n b.ledger) (tariff a fuel deg D.u.n) ∧
      Found prior b out y r l m cross ∧ Complete D b := by
  have prim : PortPrimeTarget.threshold a.tab 16 ≤ fuel := Nat.le_trans (Nat.le_max_right _ _) hc
  have startCap : PortSeedStage.threshold a.tab ≤ fuel := Nat.le_trans (Nat.le_max_left _ _) prim
  have sendCap : PortScanTariff.price a.tab (82+16) ≤ fuel := Nat.le_trans (Nat.le_max_right _ _) prim
  have margin : PortStrips.minimum a≤fuel := Nat.le_trans (Nat.le_max_left _ _) hc
  obtain ⟨w,z,prior,trees,i,entry,cold,initial⟩ := PortLaneColdLaunch.enter a reject ret
    (PortOrderPanel.lead a price ++ suffixAt a price cross right) gap tail ht wide startCap deg st
  have init := PortZeroPC.relocate (PortZeroPC.jumped z (cursor a price)) initial wide
  obtain ⟨v,_,walk,lim,loc,δ,left,right',_,hit⟩ := PortOrderPanel.run a init wide reject ret
    (suffixAt a price cross right) gap tail rfl
  rw [routeEq] at entry walk
  obtain ⟨y,b,out,r,l,m,n,path,bound,found,exact₀⟩ :=
    PortStrips.firstCharts a price cross right reject ret gap tail hit wide loc margin deg
  have pay := Nat.le_trans (PortPrimeFee.pay a prior sendCap deg)
    (monotone (PortPrefix.avail _ _) (tariff a fuel deg D.u.n))
  have stepUp := PortPrefix.progress D.positive (PortZeroBill.saved prior).1 found.toNode.valid found.grows
  have dues := booked stepUp.1 (tariff a fuel deg D.u.n)
  unfold PortStrips.debit at bound
  refine ⟨w,y,prior,b,out,r,l,m,_,join (join entry walk) path,?_,found,exact₀⟩
  omega

/-- No signed occupancy, matching, page or defect premise. All refer
to this real run rather than a functional surrogate. -/
theorem ledger {orig : Ctrl F P} {p : PortRosterBootPC.Ready t price D orig}
    {b : Cycle F P} {s : FiveStore.Store F} {r : PortRoster.Roster} {i j : Nat}
    (h : Found p b s x r i j cross) (chart : Complete D b) :
    ∃ routes storage, Charts D b.line b.purse routes storage ∧
      let notes := PortChart.Exit.indexWords b.line b.purse storage
      let event := contact b notes i j
      History D b notes routes ∧ event.Renewal D.sc D.u routes storage ∧
      PortChart.Exit.Compact.Renewed D.sc D.u event routes storage ∧
      left event D.u routes+4=D.u.m ∧
      Unused t D.u event D.d b.ledger s r b.log b.pool x := by
  obtain ⟨routes,store,table,log⟩ := chart.exact h.ready.state.circuit.phase.base
  have reload := table.loaded h
  exact ⟨routes,store,table,log,reload,reload.compact,log.remainder h,log.unused h⟩

#print axioms recorded
#print axioms ledger
end PortEpoch
