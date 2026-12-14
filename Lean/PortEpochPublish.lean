import PortEpochTrace

/-! The selected projection is an actual pair of tape words (pointer,
length) per *requested* page, pointing inside the emitted list. There
are no constraints on unused pages of the proof archive. The mask and
pivot client consumes the actual list, not a proof-dependent sort. -/
namespace PortEpoch.Physical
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

open PortGauge.Trim.Yard (vault)
open PortChart.Exit (indexWords)
open PortChart.PriceBank (program)
open PortEpoch.Later (Policy)
variable {pre₀ full : Program} {no elapsed : Nat}

def rail (n R : Nat) := R+272*physical n

structure Published (t : Table) (u : Input F P) (R : Nat) (x : Ctrl F P)
    (h : Harvest F P) : Prop where
  selected : Encoded h (rail u.n R) x
  pointers : ∀ q ∈ keys h, let i:=cell (rail u.n R) q
    q.2<physical u.n ∧ queueBase t u≤x.index i ∧
      x.index i+x.index (i+1)≤queueBase t u+x.index 22
  length : x.index 22≤physical u.n
  output : List.Perm (visits t u x) ((keys h).flatMap (peek x (rail u.n R)))

theorem Published.project (p : Published t u R x h) : List.Perm (visits t u x) h.walk := by
  rw [←p.selected.decode]
  exact p.output

theorem Published.space (p : Published t u R x h) (q : Key) (live : q∈keys h) :
    let i := cell (rail u.n R) q
    rail u.n R≤i ∧ i+1<R+280*physical u.n ∧ queueBase t u≤x.index i ∧
      x.index i+x.index (i+1)≤positions t u := by
  intro i
  obtain ⟨axis,lo,hi⟩ := p.pointers q live
  have bound := p.length
  change x.index i+x.index (i+1)≤queueBase t u+x.index 22 at hi
  refine ⟨?_,?_,lo,?_⟩
  · unfold i cell;omega
  · unfold i cell rail;split<;>omega
  · unfold positions
    unfold physical at *
    omega

structure Marked (t : Table) (u : Input F P) (h : Harvest F P) (s : Store F)
    (R : Nat) (copy : Bool) (onset : Program) (x y : Ctrl F P) : Prop where
  frame : PortCopyFrame.Frame t u x y
  live : PortClip.Live t u s y
  position : y.pc=addr onset
  free : PortTwin.Vacant (eval s) h.board.newGates
  arena : Arena t u R y
  floor : control t u.n+17≤R
  published : Published t u R y h
  dossier : Dossier copy t u h R y (visits t u y)
  cash : Shadow y (allocate t u R h.board) h

theorem Marked.staged (m : Marked t u h s R copy onset x y) :
    Staged t u h s R copy onset x y :=
  ⟨m.frame,m.live,m.position,m.free,m.arena,m.floor,
    ⟨_,m.published.project,m.dossier⟩,m.cash⟩

/-- Canonical mask input can always be recovered from the physical
buffer. No extra hypothesis that its original order is numeric. -/
theorem Marked.fromStage (m : Staged t u h s R copy onset x y)
    (p : Published t u R y h) : Marked t u h s R copy onset x y := by
  obtain ⟨_,perm,d⟩ := m.chosen
  exact ⟨m.frame,m.live,m.position,m.free,m.arena,m.floor,p,(canonical perm d).2,m.cash⟩

/-- Index windows required for the next epoch, at measured addresses.
In a real execution the proof refers to the pre-ink tape x and the
specific post-rank-test tape y. -/
structure Retained (t : Table) (u : Input F P) (R : Nat) (x y : Ctrl F P) : Prop where
  arena : Arena t u R y
  directory : ∀ i, vault u.n R+12*physical u.n≤i → i<vault u.n R+14*physical u.n →
      y.index i=x.index i
  routes : ∀ i, vault u.n R+3*physical u.n^2≤i → i<vault u.n R+4*physical u.n^2 →
      y.index i=x.index i
  limit : control t u.n+17≤R

#print axioms Published.project
#print axioms Published.space
#print axioms Marked.staged
#print axioms Marked.fromStage
end PortEpoch.Physical
