import PortEpochGauge

/-!
The physical collision itself supplies the pending line, stored clock
and winner, phase readiness, and unused exchange slots. The separate
history witness is deliberately not inferred from an unrelated
reference traversal. Its basis is tied to the same launch pivot.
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


abbrev contact (b : Cycle F P) (notes : Nat→List Nat) (i j : Nat) :=
  Harvest.signed b.line b.purse notes i j

structure History (D : Job F P) (b : Cycle F P) (notes routes : Nat→List Nat) : Prop where
  diary : SignedDiary D.u b.line b.purse notes
  roots : Roots D.sc D.u b.line
  folios : Folios D.sc D.u b.line b.purse routes
  basis : b.desk.shelf.B = (phase2 D.u D.d).B

theorem History.restart (h : Found prior b s x r i j cross) (log : History D b notes routes) :
    (contact b notes i j).Restart D.sc D.u routes := by
  let p := h.ready.state.circuit.phase
  exact log.diary.restart ⟨p.base,p.free,p.even⟩ log.roots log.folios h.hit h.separate

theorem History.remainder (h : Found prior b s x r i j cross) (log : History D b notes routes) :
    let a := contact b notes i j
    defect (a.restarted D.u routes).desk.shelf.B (graph D.u)+4=D.u.m := by
  intro a
  have initial := (PortLaunch.startCost prior.toSorted.start).2.1
  have eq : defect (phase2 D.u D.d).B (graph D.u) + 2 = D.u.m := by
    have q := PortLaunch.shelfRead prior.toSorted.start
    rw [q] at initial
    exact initial
  have old : defect a.front.desk.shelf.B (graph D.u) + 2 = D.u.m := by
    change defect b.desk.shelf.B (graph D.u) + 2 = D.u.m
    rw [log.basis]
    exact eq
  rw [(log.restart h).drop] at old
  exact old

theorem History.unused (h : Found prior b s x r i j cross) (log : History D b notes routes) :
    Unused t D.u (contact b notes i j) D.d b.ledger s r b.log b.pool x := by
  obtain ⟨p,id,unused,_⟩ := h.reserve
  let g:=h.ready.state.circuit
  refine ⟨g.session.desk,p,?_,?_,?_,unused⟩
  · have old := g.prepared
    have eq : (contact b notes i j).board.B=(phase2 D.u D.d).B := log.basis
    rw [eq,id]
    exact old
  · rw [id];rfl
  · rw [id];rfl

theorem Unused.move (entry : Unused t u h d v s r q pool x)
    (f : PortCopyFrame.Frame t u x y) (live : PortClip.Live t u s y) :
    Unused t u h d v s r q pool y := by
  obtain ⟨p,start,i,e,r⟩ := entry.tickets
  exact ⟨entry.desk,p,f.move start live,i,e,r⟩

#print axioms History.restart
#print axioms History.remainder
#print axioms History.unused
#print axioms Unused.move
end PortEpoch
