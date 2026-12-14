import PortEpochFixedTarget
import BoardChronicleFirst
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! A charged first real cross-root cursor with its structural accounting
witness. The live count is reconstructed from the executed path. -/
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

theorem recordedTied (a : Recipe .rect (2*K) (4*K+1)) (reject ret cross : Nat)
    (right gap tail : Program) (ht : D.header=header a.tab) (wide : 128≤header a.tab)
    (hc : PortStrips.threshold a≤fuel) (deg : Nat) (st : PortTracked.Start a.tab price D x) :
    ∃ (orig y : Ctrl F P) (prior : PortRosterBootPC.Ready a.tab price D orig)
      (b : Cycle F P) (out : FiveStore.Store F) (r : PortRoster.Roster) (l m n : Nat),
      Segment (step (body a price reject ret (linked a price cross right) gap tail)
        D.sc D.u) x y n ∧
      n ≤ period a fuel deg D.u.n+cost (spent D.u.n b.ledger) (tariff a fuel deg D.u.n) ∧
      Found prior b out y r l m cross ∧ Tied D b := by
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
    PortStrips.firstTie a price cross right reject ret gap tail hit wide loc margin deg
  have pay := Nat.le_trans (PortPrimeFee.pay a prior sendCap deg)
    (monotone (PortPrefix.avail _ _) (tariff a fuel deg D.u.n))
  have stepUp := PortPrefix.progress D.positive (PortZeroBill.saved prior).1 found.toNode.valid found.grows
  have dues := booked stepUp.1 (tariff a fuel deg D.u.n)
  unfold PortStrips.debit at bound
  refine ⟨w,y,prior,b,out,r,l,m,_,join (join entry walk) path,?_,found,exact₀⟩
  omega


#print axioms recordedTied
end PortEpoch
namespace PortEpoch.Physical.Fixed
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

open PortGauge.Trim (Shadow)
open PortGauge.Trim.Yard (allocate)
open PortGauge.Trim.Yard.Ink (Site Dossier)
open PortGauge.Reroll (control)
open PortChart.Exit (Harvest)
open PortBill (lines)
open PortScanArena (Arena)
open PortWalkPath (Prepared)
open PortCopyWalk (finalBook)
open PortTrace (Schedule)
open FiveStore (Store eval)
open PortPivot (Bid)
open PortRoster (Roster)
open PortStrips (linked Found)
open PortAtlas (Cycle)
open BoardCalendar (Log)
open ParityDefect (defect)
variable {h : Harvest F P} {d : Bid} {s : Store F} {r : Roster}
  {q : Log F P} {pool xs : List Nat} {R resume i j : Nat} {copy : Bool} {onset more : Program}
  {routes : Nat→List Nat} {b : Cycle F P}

open PortChart.Exit (graph Roots SignedDiary)
open PortChart.Exit.Reopen.Gauge.Mixed (Folios)
open PortPivot (phase2)
variable {t : Table} {orig : Ctrl F P} {prior : PortRosterBootPC.Ready t price D orig}
   {notes : Nat→List Nat}

open PortGauge.Trim.Yard (vault)
open PortChart.Exit (indexWords)
open PortChart.PriceBank (program)
open PortEpoch.Later (Policy)
variable {pre₀ full : Program} {no elapsed : Nat}


open PortChart.Exit.Chronicle (carried)
theorem actualArrival (a : Recipe .rect (2*K) (4*K+1)) (reject ret cross : Nat)
    (right gap tail : Program) (ht : D.header=header a.tab) (wide : 128≤header a.tab)
    (hc : PortStrips.threshold a≤fuel) (deg : Nat) (st : PortTracked.Start a.tab price D x)
    (path : Reached (body a price reject ret (linked a price cross right) gap tail) D.sc D.u x) :
    ∃ y j, Encounter a price D (body a price reject ret (linked a price cross right) gap tail)
      cross fuel deg x y j ∧
    ∃ r₀ : Receipt a price D cross fuel deg y j, carried D.u r₀.cycle.purse := by
  obtain ⟨v,y,p,b,s,r,i,k,j,run,time,hit,pages⟩ :=
    recordedTied a reject ret cross right gap tail ht wide hc deg st
  obtain ⟨routes,storage,table⟩ := pages.chart
  let a₀ : Receipt a price D cross fuel deg y j:=⟨v,p,b,s,r,i,k,routes,storage,hit,table,time⟩
  exact ⟨y,j,⟨path,st,run,hit.pc,⟨a₀⟩⟩,a₀,pages.forest⟩

#print axioms actualArrival
end PortEpoch.Physical.Fixed

