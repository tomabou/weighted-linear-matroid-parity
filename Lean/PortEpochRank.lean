import PortEpochExit

/-! Read the persistent rank at archive+5 using only fixed instruction
addresses and the real stored physical-size header. No decoded rank or
oracle is passed to the control path. -/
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

open PortChart.Exit (graph Roots SignedDiary)
open PortChart.Exit.Reopen.Gauge.Mixed (Folios)
open PortPivot (phase2)
variable {t : Table} {orig : Ctrl F P} {prior : PortRosterBootPC.Ready t price D orig}
   {notes : Nat→List Nat}

open PortChart.Replay (jumped hop hopRun)

def rankTest (t : Table) :=
  (block [.lit 10 (header t+15),.lit 12 4] ;;ₚ hop 10 (header t) 12) ;;ₚ block [.get 10 10]
def testFee (n : Nat) := physical n*15+7

structure Kept (x y : Ctrl F P) : Prop where
  low : ∀i,i<10 ∨ 36<i → y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem inspect (x : Ctrl F P) (sc : Scalars P) (u : Input F P)
    (dim : x.index (header t)=physical u.n) (actual : x.index (archive t u.n+5)=u.m) :
    ∃y,Runs sc u (rankTest t) x y (physical u.n*15+5) ∧ Kept x y ∧
      (test y (.le 10 12) ↔ u.m≤4) := by
  have hi := StencilPivotWindow.ceiling t
  let p := setI (setI x 10 (header t+15)) 12 4
  let q := jumped p 10 12 (p.index (header t))
  let y := setI q 10 (q.index (q.index 10))
  have dim₀ : p.index (header t)=physical u.n := by
    unfold p
    rw [set_ne _ _ (by omega : header t≠12),set_ne _ _ (by omega : header t≠10),dim]
  have loc : q.index 10=archive t u.n+5 := by
    unfold q jumped
    rw [set_ne _ _ (by decide : 10≠11),set_eq,dim₀]
    unfold p
    rw [set_ne _ _ (by decide : 10≠12),set_eq]
    unfold archive physical
    omega
  have stable : ∀i,i<10 ∨ 36<i → q.index i=x.index i := by
    intro i h
    unfold q jumped p
    rw [set_ne _ _ (by omega : i≠11),set_ne _ _ (by omega : i≠10),
      set_ne _ _ (by omega : i≠12),set_ne _ _ (by omega : i≠10)]
  have start : Runs sc u (block [.lit 10 (header t+15),.lit 12 4]) x p 2 :=
    straight sc u x _
  have trial := hopRun sc u p 10 (header t) 12 (by omega) (by decide) (by omega)
  refine ⟨y,((start.seq trial).seq (straight sc u q [.get 10 10])).mono ?_,
    ⟨?_,rfl,rfl,rfl⟩,?_⟩
  · rw [dim₀]
    change 2+(physical u.n*15+2)+1≤_
    omega
  · intro i h
    rw [show y.index i=q.index i from set_ne _ _ (by omega),stable _ h]
  · have bg : 36<archive t u.n+5 := by unfold archive;omega
    have four : y.index 12=4 := by
      unfold y q jumped p
      rw [set_ne _ _ (by decide : 12≠10),set_ne _ _ (by decide : 12≠11),
        set_ne _ _ (by decide : 12≠10),set_eq]
    have read : y.index 10=u.m := by
      unfold y
      rw [set_eq,loc,stable _ (.inr bg),actual]
    rw [test,read,four]

#print axioms inspect
end PortEpoch
