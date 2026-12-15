import PortChartBoundaryRenewal
import BoardFluxSpike
/-!
# Closing the signed collision-to-renewal implication

The postorder gauge, compressed naming, recharge of BR4 pages and renewed
phase input are the actual functions of the original contact and tables.
The incoming ledger may contain nested charges or backward units. No fresh
page, quietness, child-coverage, or paired-pivot hypothesis is postulated.
-/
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

theorem Harvest.Contact.leads (a : h.Contact sc u) (busy : h.Busy u)
    (p : Folios sc u h.front h.ledger routes) (both : Double h.front.desk.shelf h.ledger)
    (prior : Archive u h.front h.ledger routes storage) (old : Escorts h.ledger routes) :
    h.Leads u routes := by
  apply Boundary.flames a busy p both prior old
  intro M v k j l x pkt zero mk c no adm d on hit
  exact Boundary.tipAlternatives a pkt zero busy p both prior mk c no adm d on hit

theorem Harvest.Contact.renewal (a : h.Contact sc u) (busy : h.Busy u)
    (p : Folios sc u h.front h.ledger routes) (both : Double h.front.desk.shelf h.ledger)
    (prior : Archive u h.front h.ledger routes storage) (old : Escorts h.ledger routes) :
    h.Renewal sc u routes storage :=
  a.byLeads busy p both prior old (a.leads busy p both prior old)

theorem SignedDiary.renewal (d : SignedDiary u s w xs) (p : Harvest.Present sc u s w)
    (r : Roots sc u s) (f : Folios sc u s w routes)
    (both : Double s.desk.shelf w) (prior : Archive u s w routes storage)
    (old : Escorts w routes)
    (hit : s.desk.meet=some (i,j)) (diff : s.desk.ancestorAt i≠s.desk.ancestorAt j) :
    (Harvest.signed s w xs i j).Renewal sc u routes storage := by
  obtain ⟨paid,cards,busy⟩ := d.atMeet p.base hit
  have a : (Harvest.signed s w xs i j).Contact sc u :=
    ⟨p,cards,paid,hit,diff,r⟩
  exact a.renewal busy f both prior old

theorem SignedDiary.renewCompact (d : SignedDiary u s w xs) (p : Harvest.Present sc u s w)
    (r : Roots sc u s) (f : Folios sc u s w routes)
    (both : Double s.desk.shelf w) (prior : Archive u s w routes storage)
    (old : Escorts w routes)
    (hit : s.desk.meet=some (i,j)) (diff : s.desk.ancestorAt i≠s.desk.ancestorAt j) :
    Compact.Renewed sc u (Harvest.signed s w xs i j) routes storage :=
  (d.renewal p r f both prior old hit diff).compact

#print axioms Harvest.Contact.leads
#print axioms Harvest.Contact.renewal
#print axioms SignedDiary.renewal
#print axioms SignedDiary.renewCompact
end PortChart.Exit
