import PortEpochChronicle
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Exact restart packet: preserve historical cut labels by the checked inverse key map,
start only the epoch-local journal from the newly initialized compact matrix. -/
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

abbrev inheritKey (h : Harvest F P) (label : Nat→Nat) :=
  fun k=>label ((cut (PortChart.Exit.reserve h.board)).get k)

inductive Switched (more : Active t sc u) (resume : Nat) : Active t sc u where
  | running {v : Book F P} {x : Ctrl F P} (c : Survey t sc u v x)
      (ok : more c) : Switched more resume c
  | opened {x y : Ctrl F P} (c : Archive t sc u x) {storage : Nat→Nat→List Nat}
      (post : Restocked sc t u c.bid c.base c.event (allocate t u c.base c.event.board)
        c.path storage x y)
      (pc : y.pc=resume) (old : 2≤c.deficit)
      (f : Family) (label : Nat→Nat)
      (before : PortChart.Exit.Chronicle.Placement u c.event.ledger f label)
      (forest : PortLedger.Forest (grand u) f)
      (active : PortChart.Exit.Chronicle.Active u (compactSurvey post).line (compactSurvey post).purse
        (reset (grand u) f) (inheritKey c.event label))
      (initial : Cash u (reset (grand u) f) (32*grand u) (compactBlank u c.event c.path))
      (fresh : Journal sc u (compactBlank u c.event c.path) [])
      : Switched more resume (compactSurvey post)

theorem installCurrent (legal : u.Legal) (wide : 128≤header a.tab)
    (site : PortReplayAt.Installed (body a price reject ret middle gap tail)
      (setup a.tab) onset resume)
    (hc : threshold a extra≤fuel) (deg : Nat) {active : Active a.tab sc u}
    (c : Archive a.tab sc u x) (h : Primed onset c) (load : Loaded c)
    (deficit : 2≤c.deficit) :
    ∃ (M : FiveStore.Mat F), ∃ w y j, Account u.n w ∧ Extends (blank (P:=P) M) w ∧
      Segment (step (body a price reject ret middle gap tail) sc u) x y j ∧
      j≤cost (diff (tab u.n w) (spent u.n (blank (P:=P) M))) (tariff a fuel deg u.n) ∧
      ∃ s : Survey a.tab sc u w y, Switched active resume s ∧ Installed c s := by
  obtain ⟨storage,re⟩:=load
  obtain ⟨pc,live⟩:=h.1 deficit
  obtain ⟨y,j,b,ext,path,fee,exit₀,post,i,_⟩:=setupAt c live legal wide re site pc hc deg
  obtain ⟨f,label,p,v⟩:=h.2 deficit
  have old := p.restart c.restart
  refine ⟨(PortChart.Exit.Compact.next u c.event c.path).desk.shelf.M,_,y,j,b,ext,path,fee,compactSurvey post,?_,i⟩
  exact .opened c post exit₀ deficit f label p v (PortChart.Exit.Chronicle.launch old v)
    (Cash.begin legal (Nat.le_refl _) _ _) (Journal.begin _)


#print axioms installCurrent
end PortEpoch.Later

