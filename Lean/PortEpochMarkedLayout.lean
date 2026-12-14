import PortEpochMarked
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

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



variable {t : Table} {e : PortLedger.Record}

open PortGauge.Trim.Yard.Ink (Carry)
open PortGauge.Trim (allowance)
structure MarkedLayout (a : Recipe .rect (2*K) (4*K+1)) (price : Cmd)
    (reject ret : Nat) (middle gap tail : Program)
    (copy : Bool) (resume : Nat) (onset more : Program) : Prop where
  site : PortGauge.Trim.Yard.Ink.Marked.Site a copy ret (front a price reject middle)
    (back a price reject ret middle gap tail) reject resume onset more

theorem markedLayout (a : Recipe .rect (2*K) (4*K+1)) (price : Cmd) (reject ret : Nat)
    (middle gap start : Program) (copy : Bool) (resume : Nat) (more : Program) :
    ∃ tail, MarkedLayout a price reject ret middle gap tail copy resume
      (PortPeelSite.pre a ret (front a price reject middle) gap start) more := by
  obtain ⟨tail,link⟩ := PortGauge.Trim.Yard.Ink.Marked.site a copy ret
    (front a price reject middle) gap start reject resume more
  exact ⟨tail,⟨link⟩⟩

theorem finishMarked (legal : u.Legal) (hc : threshold a extra≤fuel)
    (deg : Nat) (plan : MarkedLayout a price reject ret middle gap tail copy resume onset more)
    (pr : h.Restart sc u routes) (budget : Account u.n v) (space : PaidSpace u v h)
    (tags : ExitData a.tab u h d v s r q pool R copy onset x e)
    (hooks : PortSeat.Hooks x u.n R h.ledger routes) (loc : PortSeat.Locator x u.n R) :
    ∃ w z j, Account u.n w ∧ Extends v w ∧ size v<size w ∧
      Segment (step (body a price reject ret middle gap tail) sc u) x z j ∧
      j ≤ PortGauge.Trim.Yard.Ink.supplement a u.n fuel deg + allowance u.n +
        cost (diff (spent u.n w) (spent u.n v)) (tariff a fuel deg u.n) ∧
      Returned a.tab sc u h d routes R resume z ∧ PortGauge.Trim.Yard.Ink.Carry a.tab u h R routes z := by
  have cap : PortGauge.Trim.minimum a≤fuel :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_left _ _) hc)
  obtain ⟨xs,order,rec₀⟩ := tags.selected
  have perm := order.trans pr.contact.exact.2.2.1
  obtain ⟨w,y,s₂,j,pairs,z,s₃,n,out,post,carry,pc,seg,pay⟩ :=
    PortGauge.Trim.Yard.Ink.Marked.execute routes pr space.aperture space.room budget tags.input tags.desk
      legal cap deg plan.site tags.pos tags.free perm tags.arena tags.floor rec₀ tags.columns hooks loc
  obtain ⟨strict,valid,grows⟩ := out.progress
  exact ⟨_,z,n,valid,grows,strict,seg,pay,⟨pr,⟨s₃,post⟩,pc⟩,carry⟩



theorem markedFee (a : Recipe .rect (2*K) (4*K+1)) (hn : 0<n) {extra lag : Nat}
    (allow : lag+201≤extra) :
    PortGauge.Trim.Yard.Ink.supplement a n fuel deg+allowance n+lag*(physical n*physical n)≤
      reserve a n fuel deg extra := by
  have z : 0<physical n:=Nat.mul_pos (by decide) hn
  have pos:=Nat.mul_pos z z
  have q : physical n*physical n≤mass n:=by
    unfold mass
    rw [←Nat.mul_assoc]
    exact Nat.le_mul_of_pos_right _ (FiveBound.width_pos hn)
  have t:=Nat.mul_le_mul allow q
  rw [Nat.add_mul] at t
  change preFee n+1+dualSupplement a n fuel deg+200*physical n*physical n+
    lag*(physical n*physical n)≤preFee n+dualSupplement a n fuel deg+extra*mass n
  rw [show 200*physical n*physical n=200*(physical n*physical n) from Nat.mul_assoc _ _ _]
  omega

#print axioms markedLayout
#print axioms finishMarked
#print axioms markedFee
end PortEpoch

