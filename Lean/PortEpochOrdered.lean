import PortEpochRead

/-! Only the selected cells of the diary are observable: one root J,
then I and J for each vertex on the two real arms. It is neither
necessary nor valid to conclude equality of unused archive pages.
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

open ForestLine.Executable (Desk Diary)
open PeelArray (Block)

abbrev Key := Bool × Nat

def armKeys (a : Desk F P) (v : Nat) : List Key :=
  let p := a.trackAt v
  (false,p.1)::p.2.flatMap (fun i => [(true,i),(false,i)])

def keys (h : Harvest F P) :=
  armKeys h.front.desk h.v ++ armKeys h.front.desk h.z

def page (d : Diary) (q : Key) := if q.1 then d.I q.2 else d.J q.2

theorem arm (d : Diary) (a : Desk F P) (v : Nat) :
    (armKeys a v).flatMap (page d)=d.armAt a v := by
  simp only [armKeys,Diary.armAt,List.flatMap_cons,List.flatMap_assoc,
    List.flatMap_nil,List.append_nil,page,Bool.false_eq_true,ite_false,ite_true]

theorem selected (h : Harvest F P) :
    (keys h).flatMap (page h.diary)=h.walk := by
  rw [keys,List.flatMap_append,arm,arm]
  rfl

/-- A concrete two-word locator, if supplied, can be checked only for
the selected requests. The theorem below is independent of its placement. -/
abbrev cell (B : Nat) (q : Key) := B+4*q.2+(if q.1 then 0 else 2)
abbrev peek (x : Ctrl F P) (B : Nat) (q : Key) :=
  read x.index (x.index (cell B q)) (x.index (cell B q+1))

def Encoded (h : Harvest F P) (B : Nat) (x : Ctrl F P) :=
  ∀ q ∈ keys h, let a:=cell B q
    x.index (a+1)=(page h.diary q).length ∧
      Block x.index (x.index a) (page h.diary q)

theorem Encoded.decode {B : Nat} (g : Encoded h B x) :
    (keys h).flatMap (peek x B)=h.walk := by
  rw [←selected h]
  have m (q) (a : q∈keys h) : peek x B q=page h.diary q := by
    obtain ⟨len,data⟩ := g q a
    rw [peek,len,exactBlock data]
  have glue (L : List Key) (sub : L ⊆ keys h) :
      L.flatMap (peek x B)=L.flatMap (page h.diary) := by
    induction L with
    | nil => rfl
    | cons q qs ih =>
      rw [List.flatMap_cons,List.flatMap_cons,m q (sub (List.mem_cons_self ..)),
        ih (fun _ i=>sub (List.mem_cons_of_mem _ i))]
  exact glue _ (fun _ z=>z)

/-- This is the narrow same-trace theorem: compare the ordered
requests and actual tape at one first-arrival PC, not arbitrary
compatible semantic histories. -/
theorem identical {B : Nat} {h' : Harvest F P} {program : Program} {pc : Nat}
    (p : Arrives program sc u z pc x i) (q : Arrives program sc u z pc y j)
    (hx : Encoded h B x) (hy : Encoded h' B y) (same : keys h=keys h') :
    h.walk=h'.walk := by
  obtain ⟨_,rfl⟩:=p.unique q
  rw [←hx.decode,←hy.decode,same]

#print axioms selected
#print axioms Encoded.decode
#print axioms identical
end PortEpoch.Physical
