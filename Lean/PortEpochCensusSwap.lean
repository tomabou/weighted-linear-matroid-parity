import PortEpochCensusSite
import PortEpochFresh
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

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
abbrev beginAt (a : Recipe .rect (2*K) (4*K+1)) (price : Cmd) (reject ret : Nat)
    (middle gap p renewal : Program) :=
  Census.branch a.tab p (endPC a price reject ret middle gap) (addr renewal)

theorem tested (pr : h.Restart sc u routes) (legal : u.Legal)
    (entry : Census.Switch t tail p i j)
    (ret₀ : Returned t sc u h d routes R (addr p) x)
    (old : PortGauge.Trim.Yard.Ink.Carry t u h R routes x) :
    ∃y n s,PortShadow.Dual t u d h (allocate t u R h.board) routes y s ∧
      PortGauge.Trim.Yard.Ink.Carry t u h R routes y ∧
      y.pc=(if left h u routes=0 then i else j) ∧
      Segment (step tail sc u) x y n ∧ n≤130*(physical u.n*physical u.n) := by
  obtain ⟨s,dual⟩:=ret₀.physical
  obtain ⟨y,k,r,f,m,lim⟩:=Census.inspect legal pr.contact dual.closed
  have eq : test y (.le 10 12) ↔ left h u routes=0:=by
    rw [m,←pr.exactB];rfl
  let w:=if left h u routes=0 then i else j
  obtain ⟨n,path,fee⟩:=entry.run r ret₀.pc w (fun h=>if_pos (eq.mp h)) (fun h=>if_neg (mt eq.mpr h))
  have fy : Census.Flat x (jump y w):=⟨f.same,f.field,f.val,f.res⟩
  exact ⟨_,n,s,Census.keepDual legal dual fy,Census.keepCarry pr old fy,rfl,path,by omega⟩

theorem swapLogged (c : Survey a.tab sc u v x)
    (hit : c.line.desk.meet=some (i,j))
    (different : c.line.desk.ancestorAt i≠c.line.desk.ancestorAt j)
    (legal : u.Legal) (hc : threshold a extra≤fuel) (credit : 331≤extra)
    (deg : Nat) (plan : Census.Site2 a price reject ret middle gap tail copy p more (addr renewal))
    (budget : Account u.n v) (space : PaidSpace u v (c.tag i j))
    (tags : ExitData a.tab u (c.tag i j) c.bid v c.store r q pool R copy
      (beginAt a price reject ret middle gap p renewal) x events)
    (hooks : PortSeat.Hooks x u.n R c.purse c.routes) (loc : PortSeat.Locator x u.n R) :
    ∃ w y n, Account u.n w ∧ Extends v w ∧
      Segment (step (body a price reject ret middle gap tail) sc u) x y n ∧
      n≤cost (diff (spent u.n w) (spent u.n v)) (tariff a fuel deg u.n) +
        reserve a u.n fuel deg extra ∧
      Swap (Launchable renewal) (endPC a price reject ret middle gap) c y := by
  have pr:=c.diary.restart c.present c.roots c.folios hit different
  obtain ⟨w,z,n,paid,extends₁,_,r,cap,ret₀,ready⟩:=
    finishMarked legal hc deg plan pr budget space tags hooks loc
  obtain ⟨y,k,s,dual,m,pc,suffix₀,fee⟩:=tested pr legal (Census.switchPlaced plan) ret₀ ready
  have lim:=markedFee (fuel:=fuel) (deg:=deg) (lag:=130) a
    (Nat.lt_of_lt_of_le legal.1 legal.2.1) credit
  have drop:=c.drop hit different dual
  change y.pc=(if (c.finish hit different dual).deficit=0 then _ else _) at pc
  refine ⟨w,y,_,paid,extends₁,join r suffix₀,by omega,i,j,R,s,hit,different,dual,?_,?_⟩
  · intro positive
    rw [if_neg (by omega)] at pc
    exact ⟨pc,m.region,m.arena,m.pin,m.log,m.hooks,m.locate,m.bound⟩
  intro was
  rw [if_pos (by omega)] at pc
  exact pc

#print axioms tested
#print axioms swapLogged
end PortEpoch.Later

