import PortEpochTransfer

/-! Split the two concrete missing links. History is a property of the
already reached collision. Staged is a producer on the original tape,
including its real placement and own cost. It is not a bound on a
whole epoch or a proposed answer. -/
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

variable {p : Program} {no : Nat}

structure Staged (t : Table) (u : Input F P) (h : Harvest F P) (s : Store F)
    (R : Nat) (copy : Bool) (onset : Program) (x y : Ctrl F P) : Prop where
  frame : PortCopyFrame.Frame t u x y
  live : PortClip.Live t u s y
  position : y.pc=addr onset
  free : PortTwin.Vacant (eval s) h.board.newGates
  arena : Arena t u R y
  floor : control t u.n+17≤R
  chosen : ∃ xs, List.Perm xs h.walk ∧ Dossier copy t u h R y xs
  cash : Shadow y (allocate t u R h.board) h

theorem Staged.ready (m : Staged t u h s R copy onset x y)
    (input : Unused t u h d v s r q pool x) :
    Ready t u h d v s r q pool R copy onset y :=
  ⟨input.move m.frame m.live,m.position,m.free,m.arena,m.floor,m.chosen,m.cash⟩

def Selector (a : Recipe .rect (2*K) (4*K+1)) (price : Cmd) (reject ret : Nat)
    (middle gap tail : Program) (sc : Scalars P) (u : Input F P) (h : Harvest F P)
    (s : Store F) (R extra : Nat) (copy : Bool) (p : Program) (no : Nat) (x : Ctrl F P) :=
  ∃y i, Segment (step (body a price reject ret middle gap tail) sc u) x y i ∧
    i+1+testFee u.n≤extra*mass u.n ∧
    Staged a.tab u h s R copy (branch a.tab p (endPC a price reject ret middle gap) no) x y

theorem settle {prior : PortRosterBootPC.Ready a.tab price D orig}
    (hc : threshold a extra≤fuel)
    (site : Site2 a price reject ret middle gap tail copy p more no)
    (hit : Found prior b s x r i j cross)
    (trace : History D b notes routes)
    (sel : Selector a price reject ret middle gap tail D.sc D.u (contact b notes i j) s
      (orig.index 2) extra copy p no x)
    (again : Carry a price reject ret middle gap tail D.sc D.u fuel deg extra
      (contact b notes i j) D.d routes (orig.index 2) no) :
    ∃ e : Engine a price reject ret middle gap tail D.sc D.u fuel deg extra,
      e.inside (D.u.m-4) b.ledger x := by
  obtain ⟨y,k,walk,expense,tags⟩ := sel
  exact close D.legal hc site (trace.restart hit) (trace.remainder hit)
    walk expense (tags.ready (trace.unused hit)) again

/-- The final-state condition in Carry is vacuous in the rank-four case;
no hypothesis about a rank-zero chart constructor is necessary. -/
theorem rankFour {prior : PortRosterBootPC.Ready a.tab price D orig}
    (hc : threshold a extra≤fuel) (deg : Nat)
    (site : Site2 a price reject ret middle gap tail copy p more no)
    (hit : Found prior b s x r i j cross)
    (trace : History D b notes routes)
    (sel : Selector a price reject ret middle gap tail D.sc D.u (contact b notes i j) s
      (orig.index 2) extra copy p no x)
    (small : D.u.m=4) :
    ∃ e : Engine a price reject ret middle gap tail D.sc D.u fuel deg extra,
      e.inside (D.u.m-4) b.ledger x :=
  settle hc site hit trace sel (fun _ big _=>by omega)

#print axioms settle
#print axioms rankFour
end PortEpoch
