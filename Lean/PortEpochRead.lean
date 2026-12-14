import PortEpochRecord

/-!
Concrete observations, independent of the signed proof annotations.
A common **first** arrival has a common machine state even if two proofs
supply different step counts. Matching the actual emitted visit buffer
then yields permutation equality; this is the exact premise accepted
by the proved mask/copy client. No independence of all ghost pages.
-/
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

open PeelArray (Block)

def read (f : Nat→Nat) (p : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => f p::read f (p+1) n

theorem exactBlock {f : Nat→Nat} {p : Nat} {xs : List Nat} (m : Block f p xs) :
    read f p xs.length=xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons i xs ih =>
    rw [List.length_cons,read,m.1,ih m.2]

abbrev visits (t : Table) (u : Input F P) (y : Ctrl F P) :=
  read y.index (queueBase t u) (y.index 22)

theorem canonical {ys : List Nat}
    (ordered : List.Perm ys h.walk) (layout : Dossier copy t u h R x ys) :
    List.Perm (visits t u x) h.walk ∧ Dossier copy t u h R x (visits t u x) := by
  have obs : visits t u x=ys := by rw [visits,layout.len,exactBlock layout.data]
  rw [obs]
  exact ⟨ordered,layout⟩

theorem deterministic {σ K O : Type} {c : σ→Op σ K O} {u v w : σ} {r : Nat}
    (a : Segment c u v r) (b : Segment c u w r) : v=w := by
  induction a with
  | stay => cases b; rfl
  | go step _ ih =>
    cases b with
    | go alt h =>
      have eq := step.symm.trans alt
      cases eq
      exact ih h

/-- First arrival is checked on the steps of the actual program,
rather than defined by what can be proved at its destination. -/
structure Arrives (body : Program) (sc : Scalars P) (u : Input F P)
    (start : Ctrl F P) (dest : Nat) (x : Ctrl F P) (j : Nat) : Prop where
  path : Segment (step body sc u) start x j
  pc : x.pc=dest
  least : ∀ k z, Segment (step body sc u) start z k → z.pc=dest → j≤k

theorem Arrives.unique {program : Program} {pc : Nat}
    (p : Arrives program sc u z pc x i) (q : Arrives program sc u z pc y j) :
    i=j ∧ x=y := by
  have eq := Nat.le_antisymm (p.least _ _ q.path q.pc) (q.least _ _ p.path p.pc)
  subst j
  exact ⟨rfl,deterministic p.path q.path⟩

theorem emitted {h' : Harvest F P} {R' : Nat} {copy' : Bool}
    {program : Program} {pc : Nat} {ys : List Nat}
    (p : Arrives program sc u z pc x i) (q : Arrives program sc u z pc y j)
    (lx : List.Perm xs h.walk) (dx : Dossier copy t u h R x xs)
    (ly : List.Perm ys h'.walk) (dy : Dossier copy' t u h' R' y ys) :
    List.Perm h.walk h'.walk := by
  obtain ⟨_,rfl⟩:=p.unique q
  exact (canonical lx dx).1.symm.trans (canonical ly dy).1

#print axioms canonical
#print axioms Arrives.unique
#print axioms emitted
end PortEpoch.Physical
