import PortEpochAwake
import BoardChronicleSettle
import BoardUniform
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Persistent signed state and the actual paid samples immediately
before a zero, clock or cap action. Label maps are NOT physical owner
indices and are never inferred from a new local journal. -/
namespace PortEpoch.Later
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical Word
open PortChart.Exit
open PortBill (physical)
open ForestLine.Executable (Desk)
open TensorBlocks (Table)
open PortRoster (Roster)
open PortPivot (Bid)
open PortPrefix (Book)
open FiveStore (Store)
open PortChart.Exit.RoundState.Rotor (Sheet Ready)
open PortChart.Exit.SignedSweep (populateVia populatedVia Flags)
open PortChart.Exit.Sweeper (Realized)
open PortOwnerView (View)
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {V : Book F P} {t : Table} {x : Ctrl F P}


open PortChart.Exit.Chronicle (Cash Tail Journal)
open BoardCalendar (Sample Log)
structure AwakeJournal (g : Awake t sc u V x) (D : PortLedger.Record)
    (label : Nat→Nat) (pts : List (Sample F P)) (l : Log F P) : Prop where
  active : PortChart.Exit.Chronicle.Active u g.X.line g.X.book D label
  cash : Cash u D (g.X.valRank u D) V
  jrn : Journal sc u V pts
  tail : Tail sc pts l
  same : l.desk=g.X.line.desk
  re : l.Reversible g.X.line.mark
  cov : l.Covered
  uniform : l.Uniform

variable {g : Awake t sc u V x} {D : PortLedger.Record}
  {label : Nat→Nat} {pts : List (Sample F P)} {l : Log F P}

theorem AwakeJournal.account (q : AwakeJournal g D label pts l) (legal : u.Legal) : Account u.n V :=
  q.cash.account q.active q.jrn legal ⟨g.s,g.prior⟩

theorem AwakeJournal.headroom (q : AwakeJournal g D label pts l) :
    FiveStoreBudget.adds V.log.edits ≤ 111*PortBill.lines u.m u.n+4 :=
  q.cash.bound q.active

#print axioms AwakeJournal.account
#print axioms AwakeJournal.headroom
end PortEpoch.Later
