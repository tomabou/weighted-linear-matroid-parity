import PortEpochCurrent
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Local obligation for all subsequent augmentations. Neither a general
post-compaction algorithm nor a theorem about arbitrary matrix powers is
an input. The remaining moves are the in-phase scan transitions and the
actual contact prepass into fixed control addresses. -/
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


open PortBufferStart (blank)
open PortSeat (Restocked)
open PortChart.Exit.Chronicle (reset Journal)
open PortChart.Exit.Compact (cut)
open FiveRoundsLedger (Family)


abbrev transaction (a : Recipe .rect (2*K) (4*K+1)) (price : Cmd)
    (reject ret : Nat) (middle gap p : Program) (resume : Nat) :=
  beginAt a price reject ret middle gap (Census.gate a.tab p resume) p

inductive Move (a : Recipe .rect (2*K) (4*K+1)) (price : Cmd) (reject ret : Nat)
    (middle gap tail : Program) (copy : Bool) (p : Program) (resume : Nat)
    (fuel deg extra : Nat) (running : Active a.tab sc u) (c : Survey a.tab sc u v x) : Prop where
  | tick {w : Book F P} {y : Ctrl F P} {j : Nat}
      (paid : Account u.n w) (ext : Extends v w) (strict : size v<size w)
      (lead : Segment (step (body a price reject ret middle gap tail) sc u) x y j)
      (price₀ : j≤cost (diff (spent u.n w) (spent u.n v)) (tariff a fuel deg u.n))
      (s : Survey a.tab sc u w y) (ok : running s) (pages : Pages s) (same : s.deficit=c.deficit)
  | meet {z : Ctrl F P} {lag R i j rank : Nat} {chron events : PortLedger.Record}
      {label : Nat→Nat} {r : Roster} {q : Log F P} {pool : List Nat}
      (hit : c.line.desk.meet=some (i,j))
      (different : c.line.desk.ancestorAt i≠c.line.desk.ancestorAt j)
      (hist : PortChart.Exit.Chronicle.Active u c.line c.purse chron label)
      (cash : Cash u chron rank v)
      (lead : Segment (step (body a price reject ret middle gap tail) sc u) x z lag)
      (lagged : lag+331*mass u.n≤extra*mass u.n)
      (tags : ExitData a.tab u (c.tag i j) c.bid v c.store r q pool R copy
        (transaction a price reject ret middle gap p resume) z events)
      (hooks : PortSeat.Hooks z u.n R c.purse c.routes)
      (loc : PortSeat.Locator z u.n R)

def Local (a : Recipe .rect (2*K) (4*K+1)) (price : Cmd) (reject ret : Nat)
    (middle gap tail : Program) (copy : Bool) (p : Program) (resume : Nat)
    (fuel deg extra : Nat) (running : Active a.tab sc u) :=
  ∀{v x} (c : Survey a.tab sc u v x),Switched running resume c→Pages c→Account u.n v→
    2≤c.deficit→Move a price reject ret middle gap tail copy p resume fuel deg extra running c

variable {running : Active a.tab sc u}

def policy (legal : u.Legal) (wide : 128≤header a.tab) (hc : threshold a extra≤fuel)
    (stage : Census.Together a price reject ret middle gap tail copy p more resume)
    (localMoves : Local a price reject ret middle gap tail copy p resume fuel deg extra running) :
    FlexiblePolicy a price reject ret middle gap tail sc u fuel deg extra where
  allow := Primed p
  active := Switched running resume
  install c current ready pos := installCurrent legal wide stage.ready hc deg c current ready pos
  react c v₀ pages account room := by
    cases localMoves c v₀ pages account room with
    | tick paid ext strict lead price₀ s ok pages same =>
      exact ⟨_,_,_,paid,ext,lead,.inl ⟨strict,price₀,s,.running s ok,pages,same⟩⟩
    | meet hit different hist cash lead lagged tags hooks loc =>
      obtain ⟨w,y,j,b,e,r,f,post⟩:=swapDiary c hit different legal hc deg stage account
        hist cash lead lagged tags hooks loc
      exact ⟨w,y,j,b,e,r,.inr ⟨f,post⟩⟩

def engine (legal : u.Legal) (wide : 128≤header a.tab) (hc : threshold a extra≤fuel)
    (stage : Census.Together a price reject ret middle gap tail copy p more resume)
    (localMoves : Local a price reject ret middle gap tail copy p resume fuel deg extra running) :
    Engine a price reject ret middle gap tail sc u fuel deg extra :=
  (policy legal wide hc stage localMoves).engine legal

#print axioms policy
#print axioms engine
end PortEpoch.Later

