import PortEpochEntry

/-!
A *later* epoch starts with an actual sparse tape, concrete signed prices
and a post-augmentation normalized station. The physical remapping of
logical labels need not be the identity. The live map below is local to
each checkpoint; it is not a claim that a large logical index can be
dereferenced at unit cost.
-/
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

open ForestLine.Executable (Frontline)
open PortChart.Exit (Books)
open PortBufferStart (blank)

structure Archive (t : Table) (sc : Scalars P) (u : Input F P) (x : Ctrl F P) where
  event : Harvest F P
  bid : Bid
  path : Nat→List Nat
  base : Nat
  store : Store F
  restart : event.Restart sc u path
  physical : PortShadow.Dual t u bid event (allocate t u base event.board) path x store

abbrev Archive.deficit (c : Archive t sc u x) := left c.event u c.path
abbrev Archive.zero (c : Archive t sc u x) : Book F P := blank (eval c.store)

theorem Archive.account (c : Archive t sc u x) (legal : u.Legal) : Account u.n c.zero :=
  Account.ofCertified legal.1 legal.2.1 (PortBufferStart.certified _ _ _)

theorem Archive.exit (c : Archive a.tab sc u x)
    (last : c.deficit=0) (pc : x.pc=endPC a price reject ret middle gap) :
    PortTrueExit.Ready a ret (front a price reject middle) gap sc u x := by
  have old : Returned a.tab sc u c.event c.bid c.path c.base x.pc x :=
    ⟨c.restart,⟨c.store,c.physical⟩,rfl⟩
  exact old.ready last pc

structure Alias (N : Nat) (axes : List Nat) where
  slot : Nat→Nat
  small : ∀ i ∈ axes, slot i < N
  unique : (axes.map slot).Nodup

/-- Checkpoints are taken between complete calendar moves, not within
a transaction. This record contains no estimate of the running time. -/
structure Survey (t : Table) (sc : Scalars P) (u : Input F P) (v : Book F P)
    (x : Ctrl F P) where
  line : Frontline F P
  purse : Books P
  notes : Nat→List Nat
  routes : Nat→List Nat
  bid : Bid
  store : Store F
  present : Harvest.Present sc u line purse
  diary : SignedDiary u line purse notes
  roots : Roots sc u line
  folios : Folios sc u line purse routes
  aliases : Alias (physical u.n) line.desk.shelf.axes
  buffer : PortClip.Live t u store x
  table : ∀ i ∈ line.desk.shelf.rows, ∀ j ∈ line.desk.shelf.cols,
    eval store (aliases.slot i) (aliases.slot j)=line.desk.shelf.M i j
  history : FiveStoreBudget.run (width u.n) (FiveStore.initial v.initial) v.log.edits =
      some (store,v.resets)
  flags : PortBatchArchive.Banks t u bid (initialLabels u line.desk.shelf.B) x

abbrev Survey.deficit (c : Survey t sc u v x) :=
  defect c.line.desk.shelf.B (graph u)

abbrev Survey.tag (c : Survey t sc u v x) (i j : Nat) :=
  Harvest.signed c.line c.purse c.notes i j

def Survey.finish (c : Survey t sc u v x)
    (hit : c.line.desk.meet=some (i,j))
    (different : c.line.desk.ancestorAt i≠c.line.desk.ancestorAt j)
    (dual : PortShadow.Dual t u c.bid (c.tag i j)
      (allocate t u R (c.tag i j).board) c.routes y s) : Archive t sc u y :=
  ⟨c.tag i j,c.bid,c.routes,R,s,
    c.diary.restart c.present c.roots c.folios hit different,dual⟩

theorem Survey.drop (c : Survey t sc u v x)
    (hit : c.line.desk.meet=some (i,j))
    (different : c.line.desk.ancestorAt i≠c.line.desk.ancestorAt j)
    (dual : PortShadow.Dual t u c.bid (c.tag i j)
      (allocate t u R (c.tag i j).board) c.routes y s) :
    c.deficit = (c.finish hit different dual).deficit+2 :=
  (c.finish hit different dual).restart.drop

#print axioms Archive.exit
#print axioms Survey.drop
end PortEpoch
