import PortEpochSetup
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Exact installation at a fixed continuation site with the next normalized epoch charged
to its own initializer. The allow/active predicates can retain the original control PC. -/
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

open PortController (span)
open PortChart.Exit (indexWords Double Escorts)
variable {storage : Nat→Nat→List Nat}


open PortBufferStart (blank)
open PortChart.Exit.Compact
open PortSeat (Restocked)
variable {storage : Nat→Nat→List Nat} {p : PortGauge.Trim.Region}


open PortGauge.Trim (Logged)
open PortGauge.Trim.Yard (Fenced)
open PortDispatchSteps (total)
open PortTwin.Masks (Crossing)
open PortSeat (Hooks Locator)



theorem sameBook (v : Book F P) : Extends v v :=
  ⟨rfl,List.prefix_refl _,List.prefix_refl _,List.prefix_refl _,List.prefix_refl _⟩

theorem setupAt (c : Archive a.tab sc u x) (live : Cargo c) (legal : u.Legal)
    (wide : 128≤header a.tab) (newer : c.event.Renewal sc u c.path storage)
    (site : PortReplayAt.Installed (body a price reject ret middle gap tail)
      (setup a.tab) onset resume) (pc : x.pc=addr onset)
    (hc : threshold a extra≤fuel) (deg : Nat) :
    let w := compactBlank u c.event c.path
    ∃y j, Account u.n w ∧ Extends w w ∧
      Segment (step (body a price reject ret middle gap tail) sc u) x y j ∧
      j≤cost (diff (tab u.n w) (spent u.n w)) (tariff a fuel deg u.n) ∧
      y.pc=resume ∧
      ∃post : Restocked sc a.tab u c.bid c.base c.event (allocate a.tab u c.base c.event.board)
        c.path storage x y, Installed c (compactSurvey post) ∧ Pages (compactSurvey post) := by
  intro w
  obtain ⟨y,run,b⟩:=setupRun c live legal wide newer
  obtain ⟨j,p,cap⟩:=PortReplayAt.invoke site pc run
  have old:=sameBook w
  have paid:=setupPrice (Nat.lt_of_lt_of_le legal.1 legal.2.1) hc deg
  refine ⟨_,j,compactAccount legal _ _,old,p,?_,rfl,b.next _,compactInstalled c _,compactPages _⟩
  rw [PortBufferStart.balance u.n old]
  omega

namespace Later

def Launchable (onset : Program) : Keep t sc u :=
  fun {x} c => 2≤c.deficit → x.pc=addr onset ∧ Cargo c

def NewRound (active : Active t sc u) (resume : Nat) : Prop :=
  ∀ {x y : Ctrl F P} (c : Archive t sc u x) {storage : Nat→Nat→List Nat}
    (post : Restocked sc t u c.bid c.base c.event (allocate t u c.base c.event.board)
        c.path storage x y), y.pc=resume → 2≤c.deficit → active (compactSurvey post)

theorem installCompact (legal : u.Legal) (wide : 128≤header a.tab)
    (site : PortReplayAt.Installed (body a price reject ret middle gap tail)
      (setup a.tab) onset resume)
    (hc : threshold a extra≤fuel) (deg : Nat) {active : Active a.tab sc u}
    (start : NewRound active resume)
    (c : Archive a.tab sc u x) (h : Launchable onset c) (load : Loaded c)
    (deficit : 2≤c.deficit) :
    ∃ (M : FiveStore.Mat F), ∃ w y j, Account u.n w ∧ Extends (blank (P:=P) M) w ∧
      Segment (step (body a price reject ret middle gap tail) sc u) x y j ∧
      j≤cost (diff (tab u.n w) (spent u.n (blank (P:=P) M))) (tariff a fuel deg u.n) ∧
      ∃ s : Survey a.tab sc u w y, active s ∧ Installed c s := by
  obtain ⟨storage,re⟩:=load
  obtain ⟨pc,live⟩:=h deficit
  obtain ⟨y,j,b,ext,path,fee,exit₀,post,i,_⟩:=setupAt c live legal wide re site pc hc deg
  exact ⟨(PortChart.Exit.Compact.next u c.event c.path).desk.shelf.M,_,y,j,b,ext,path,fee,compactSurvey post,start c post exit₀ deficit,i⟩

#print axioms setupAt
#print axioms installCompact
end Later
end PortEpoch

