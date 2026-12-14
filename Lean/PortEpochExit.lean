import PortEpochHistory
import PortEpochSplice

/-! The actual normalized proposal and the physically rewritten status
flags supply the terminal odd-set proof. No endpoint or optimum is read
from an oracle. This works for any stage at defect zero; the first-stage
rank-four branch will be a specialization. -/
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

open PortTrueExit (Witness)

abbrev left (h : Harvest F P) (u : Input F P) (routes : Nat→List Nat) :=
  defect (h.restarted u routes).desk.shelf.B (graph u)

theorem Returned.ready (m : Returned a.tab sc u h d routes R resume x)
    (done : left h u routes=0) (pos : resume=addr (PortRelease.before a ret middle gap)) :
    PortTrueExit.Ready a ret middle gap sc u x := by
  obtain ⟨s,g⟩:=m.physical
  have end₀ : defect h.board.B' (graph u)=0 := by
    rw [←m.restart.exactB]
    exact done
  have saved := g.closed.banks.archive (B:=h.board.B')
    (fun j _ => by simp only [initialLabels,decide_eq_true_eq])
  exact ⟨m.pc.trans pos,g.closed.empty,g.closed.scene.live.live.dim,d,h.board.B',Nat,
    saved,⟨m.restart.contact.certificate end₀⟩⟩

/-- Empty tail; the result is already at the physical exit address. -/
def done (a : Recipe .rect (2*K) (4*K+1)) (price : Cmd) (reject ret : Nat)
    (middle gap tail : Program) (sc : Scalars P) (u : Input F P) (fuel deg extra : Nat) :
    Engine a price reject ret middle gap tail sc u fuel deg extra where
  boundary := fun r x => r=0 ∧ PortTrueExit.Ready a ret (front a price reject middle) gap sc u x
  inside := fun _ _ _ => False
  enter r x h := by have := h.1;omega
  advance _ _ _ _ nocase := False.elim nocase
  stop _ terminal := terminal.2

/-- A low-register routing command with immutable field/value tapes
preserves the entire post-augmentation chart. -/
theorem Returned.after (m : Returned t sc u h d routes R resume x)
    (legal : u.Legal) (low : ∀i,i<10 ∨ 36<i → y.index i=x.index i)
    (f : y.field=x.field) (p : y.value=x.value) (res : y.result=x.result)
    (dest : Nat) : Returned t sc u h d routes R dest (jump y dest) := by
  obtain ⟨s,g⟩ := m.physical
  have only : PortShadow.Only x y 0 (PortBill.physical u.n) := ⟨low,fun i _=>congrFun p i,f,res⟩
  have safe : 0+2*PortBill.physical u.n≤(allocate t u R h.board).B := by
    unfold allocate PortGauge.Trim.Yard.layout
    dsimp only
    omega
  have c := PortShadow.closedBefore only legal g.closed safe
  have l := g.layer.before g.closed.last only safe
  have same : PortShadow.Dual t u d h (allocate t u R h.board) routes y s := by
    refine ⟨c,l,?_,?_⟩
    · intro i mi
      rw [PortDeadlineMerge.key,p]
      exact g.signed i mi
    · intro i mi
      rw [PortDeadlineMerge.key,p]
      exact g.active i mi
  exact ⟨m.restart,⟨s,PortGauge.Trim.dualRelocate same dest⟩,rfl⟩

#print axioms Returned.ready
#print axioms Returned.after
#print axioms done
end PortEpoch
