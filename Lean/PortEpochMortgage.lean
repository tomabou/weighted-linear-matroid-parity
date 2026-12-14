import PortEpochFresh
/-! One outstanding blank copy at the final exchange of a phase.
A fresh overlay must be *paid*: charge a full additional period on
that branch alone, via a constant enlargement of the rebuild reserve.
The term with the rectangular kernel is kept in the inequality. -/
namespace PortEpoch.Later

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

set_option maxHeartbeats 720000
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
  {q : Log F P} {pool xs : List Nat} {R resume i j : Nat} {copy : Bool} {onset : Program}
  {routes : Nat→List Nat} {b : Cycle F P}

open PortChart.Exit (graph Roots SignedDiary)
open PortChart.Exit.Reopen.Gauge.Mixed (Folios)
open PortPivot (phase2)
variable {t : Table} {orig : Ctrl F P} {prior : PortRosterBootPC.Ready t price D orig}
   {notes : Nat→List Nat}

variable {no : Nat}

open PortBufferStart (blank)


def inflate (a : Recipe .rect (2*K) (4*K+1)) (fuel : Nat) :=
  fuel+256*PortDispatchSteps.total a fuel

theorem bigger (a : Recipe .rect (2*K) (4*K+1)) (fuel : Nat) : fuel ≤ inflate a fuel :=
  Nat.le_add_right _ _

theorem more (a : Recipe .rect (2*K) (4*K+1)) (fuel deg n : Nat) (b : Bill) :
    cost b (tariff a fuel deg n)≤cost b (tariff a (inflate a fuel) deg n) := by
  rw [tariff,tariff,PortFuel.scale,PortFuel.scale]
  have h:=bigger a fuel
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by unfold PortDispatchSteps.total;omega))

theorem moreResets (hn : 0<n) : resetLimit n ≤ 5*(3*physical n / width n) := by
  let N:=physical n
  let w:=width n
  have pos : 0<w:=FiveBound.width_pos hn
  have ample : w≤N:=by have := FiveBound.width_le hn; unfold w N physical; omega
  let q:=3*N/w
  have sq : 3*N < (q+1)*w:=(Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  have u : (4*N/w)*w≤4*N:=Nat.div_mul_le_self _ _
  have k: 1≤q:=(Nat.le_div_iff_mul_le pos).mpr (by omega)
  have cmp : 4*N/w ≤ 2*q:=by
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [Nat.add_mul,Nat.one_mul] at sq
    rw [Nat.mul_assoc];omega
  change 4*N/w+3≤5*q
  omega

theorem oldPrice (hn:0<n) (M : Nat) :
    cost (ceiling n) (PortBill.rent n M) ≤
      256*(3*physical n*(physical n*width n)+(3*physical n/width n)*((physical n)^2+M)) := by
  have h:=Nat.mul_le_mul_left (14*(physical n)^2) (PortBill.levels hn)
  have d:=Nat.mul_le_mul_right ((physical n)^2+M) (moreResets hn)
  simp only [ceiling,cost,PortBill.rent,Bill.price,Nat.mul_one,Nat.mul_assoc,Nat.pow_two] at h d ⊢
  rw [Nat.mul_left_comm (physical n) 10,Nat.mul_left_comm (physical n) 10] at h
  omega

theorem reserveMore (a : Recipe .rect (2*K) (4*K+1)) (hn:0<n) (fuel deg extra:Nat) :
    period a fuel deg n+reserve a n fuel deg extra ≤ reserve a n (inflate a fuel) deg extra := by
  let u:=3*physical n*(physical n*width n)+(3*physical n/width n)*((physical n)^2+kernel a n)
  have d : period a fuel deg n≤PortAdaptive.factor (PortDispatchSteps.total a fuel) deg n*(256*u):=by
    rw [period,tariff,PortFuel.scale]
    exact Nat.mul_le_mul_left _ (oldPrice hn _)
  have lev : PortAdaptive.factor (inflate a fuel) deg n =
      PortAdaptive.factor fuel deg n+256*PortAdaptive.factor (PortDispatchSteps.total a fuel) deg n:=by
    rw [PortAdaptive.factor,inflate,Nat.add_mul,Nat.mul_assoc];rfl
  have ext : PortAdaptive.factor fuel deg n*u+period a fuel deg n ≤
      PortAdaptive.factor (inflate a fuel) deg n*u:=by
    rw [lev,Nat.add_mul,Nat.mul_assoc]
    rw [Nat.mul_left_comm] at d
    exact Nat.add_le_add_left d _
  unfold reserve dualSupplement passFee
  rw [PortChart.Exit.Reopen.Gauge.Device.rate,PortChart.Exit.Reopen.Gauge.Device.rate]
  unfold u kernel at ext
  omega

#print axioms reserveMore
end PortEpoch.Later
