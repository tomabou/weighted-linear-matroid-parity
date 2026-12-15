import PortChartBoundaryFlame
import PortAliasArchive
import PortAliasEscorts

/-! Exact signed restart, before and after deterministic name compression.
The table of BR4 witnesses is the executable reload, not a fresh choice. -/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable
open ParityDefect (defect)
open ParityBridge (Basis)
open PortPivot (normalized)
open Reopen Reopen.Gauge Reopen.Gauge.Heritage Reopen.Gauge.Mixed
open PortController (span)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
set_option maxRecDepth 7000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w : Books P}
  {xs routes : Nat→List Nat} {h : Harvest F P} {i j : Nat} {storage : Nat→Nat→List Nat}


structure Harvest.Renewal (sc : Scalars P) (u : Input F P) (h : Harvest F P)
    (routes : Nat→List Nat) (storage : Nat→Nat→List Nat) : Prop where
  restart : h.Restart sc u routes
  archive : Archive u (h.restarted u routes) (reserve h.board) (nextRoutes h routes)
    (h.reload sc u storage)
  escorts : Escorts (reserve h.board) (nextRoutes h routes)

theorem Harvest.Contact.byLeads (a : h.Contact sc u) (busy : h.Busy u)
    (p : Folios sc u h.front h.ledger routes) (both : Double h.front.desk.shelf h.ledger)
    (prior : Archive u h.front h.ledger routes storage) (old : Escorts h.ledger routes)
    (paths : h.Leads u routes) : h.Renewal sc u routes storage :=
  ⟨a.restart busy p,(a.leadExact busy p both prior).mpr paths,Escorts.restarted a busy p old⟩

structure Compact.Renewed (sc : Scalars P) (u : Input F P) (h : Harvest F P)
    (routes : Nat→List Nat) (storage : Nat→Nat→List Nat) : Prop where
  ready : Compact.Ready sc u (Compact.next u h routes)
    (Compact.accounts (span u) (reserve h.board)) (Compact.routed (span u) h routes)
  archived : Archive u (Compact.next u h routes)
    (Compact.accounts (span u) (reserve h.board)) (Compact.routed (span u) h routes)
    (Compact.kept (span u) (reserve h.board) (h.reload sc u storage))
  escorts : Escorts (Compact.accounts (span u) (reserve h.board)) (Compact.routed (span u) h routes)
  exactB : (Compact.next u h routes).desk.shelf.B=h.board.B'
  basis : Basis (normalized u) u.rows (Compact.next u h routes).desk.shelf.B
  drop : defect h.front.desk.shelf.B (graph u) =
    defect (Compact.next u h routes).desk.shelf.B (graph u)+2
  terminal : defect (Compact.next u h routes).desk.shelf.B (graph u)=0 → u.right (h.result sc u)

theorem Harvest.Renewal.compact (r : h.Renewal sc u routes storage) :
    Compact.Renewed sc u h routes storage := by
  have a := r.restart
  exact ⟨Compact.ready a, Compact.archived a r.archive,Compact.compactEscorts _ r.escorts,
    a.exactB, a.exactB.symm ▸ a.basis, a.drop, a.finished⟩

#print axioms Harvest.Contact.byLeads
#print axioms Harvest.Renewal.compact
end PortChart.Exit
