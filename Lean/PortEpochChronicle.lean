import PortEpochCensusSwap
import BoardChronicleBudget
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! No spare-ticket axiom: carry the live forest witness, charge the prepass and test to the actual reserve, and bound current edits via the diary. -/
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



variable {events : PortLedger.Record}

variable {p renewal : Program}

open PortChart.Exit.Chronicle (carried Cash)
open PortController (grand)
variable {label : Nat→Nat} {rank lag : Nat} {chron : PortLedger.Record}

def Primed (onset : Program) : Keep t sc u := fun {_} c =>
  Launchable onset c ∧ (2≤c.deficit → carried u c.event.ledger)

theorem fromDiary (legal : u.Legal) (ok : h.Contact sc u)
    (hist : PortChart.Exit.Chronicle.Active u h.front h.ledger chron label)
    (cash : Cash u chron rank v) : PaidSpace u v h := by
  have bound:=hist.hist.place.bound hist.hist.valid.final ok.phase.base.escrow.unique
  rw [dimension u] at bound
  have pos:=(PortBill.dimensions legal.1 legal.2.1).1
  exact PaidSpace.measured legal ok (cash.bound hist) (by omega)

theorem savedFee (a : Recipe .rect (2*K) (4*K+1)) (hn : 0<n)
    (lagged : lag+331*mass n≤extra*mass n) :
    lag+(PortGauge.Trim.Yard.Ink.supplement a n fuel deg+PortGauge.Trim.allowance n+
      130*(physical n*physical n))≤reserve a n fuel deg extra := by
  have e:=markedFee (extra:=331) (fuel:=fuel) (deg:=deg) (lag:=130) a hn (by decide)
  unfold reserve at e ⊢
  omega

theorem swapDiary (c : Survey a.tab sc u v x)
    (hit : c.line.desk.meet=some (i,j))
    (different : c.line.desk.ancestorAt i≠c.line.desk.ancestorAt j)
    (legal : u.Legal) (hc : threshold a extra≤fuel) 
    (deg : Nat) (plan : Census.Site2 a price reject ret middle gap tail copy p more (addr renewal))
    (budget : Account u.n v) (hist : PortChart.Exit.Chronicle.Active u c.line c.purse chron label)
    (cash : Cash u chron rank v)
    (lead : Segment (step (body a price reject ret middle gap tail) sc u) x z lag)
    (lagged : lag+331*mass u.n≤extra*mass u.n)
    (tags : ExitData a.tab u (c.tag i j) c.bid v c.store r q pool R copy
      (beginAt a price reject ret middle gap p renewal) z events)
    (hooks : PortSeat.Hooks z u.n R c.purse c.routes) (loc : PortSeat.Locator z u.n R) :
    ∃ w y n, Account u.n w ∧ Extends v w ∧
      Segment (step (body a price reject ret middle gap tail) sc u) x y n ∧
      n≤cost (diff (spent u.n w) (spent u.n v)) (tariff a fuel deg u.n) +
        reserve a u.n fuel deg extra ∧
      Swap (Primed renewal) (endPC a price reject ret middle gap) c y := by
  have pr:=c.diary.restart c.present c.roots c.folios hit different
  have space:=fromDiary legal pr.contact hist cash
  obtain ⟨w,z,n,paid,extends₁,_,r,cap,ret₀,ready⟩:=
    finishMarked legal hc deg plan pr budget space tags hooks loc
  obtain ⟨y,k,s,dual,m,pc,suffix₀,fee⟩:=tested pr legal (Census.switchPlaced plan) ret₀ ready
  have lim:=savedFee (fuel:=fuel) (deg:=deg) a
    (Nat.lt_of_lt_of_le legal.1 legal.2.1) lagged
  have drop:=c.drop hit different dual
  change y.pc=(if (c.finish hit different dual).deficit=0 then _ else _) at pc
  refine ⟨w,y,_,paid,extends₁,join lead (join r suffix₀),by omega,i,j,R,s,hit,different,dual,⟨?_,fun _=>⟨_,_,hist.hist.place,hist.hist.valid.final⟩⟩,?_⟩
  · intro positive
    rw [if_neg (by omega)] at pc
    exact ⟨pc,m.region,m.arena,m.pin,m.log,m.hooks,m.locate,m.bound⟩
  intro was
  rw [if_pos (by omega)] at pc
  exact pc


#print axioms fromDiary
#print axioms savedFee
#print axioms swapDiary
end PortEpoch.Later

