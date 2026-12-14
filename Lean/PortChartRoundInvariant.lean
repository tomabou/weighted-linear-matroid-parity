import PortChartContactRoots
import PortChartBoundaryIgnition
import BoardPageNext
import BoardEscortsEvent
import BoardMassJourney
import BoardCeilingJourney
import BoardReserveJourney
import BoardDoubleSteps
/-! The data needed to search again with signed maximal blocks.  The
stored words use the lookup table read by the algorithm; reachability
does not require a separate allocation of BR4 witnesses. -/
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
variable {z : Frontline F P} {b : Books P} {k t d : Nat} {δ : Lex P}
open ParityGuard (Closed)


structure RoundInvariant (sc : Scalars P) (u : Input F P) (s : Frontline F P)
    (w : Books P) (routes : Nat→List Nat) (storage : Nat→Nat→List Nat) : Prop where
  mounted : Mounted sc u s w
  even : u.m%2=0
  roots : Roots sc u s
  folios : Folios sc u s w routes
  both : Double s.desk.shelf w
  prior : Archive u s w routes storage
  escorts : Escorts w routes
  season : Season s w

theorem Compact.Renewed.invariant (a : Compact.Renewed sc u h routes storage) :
    RoundInvariant sc u (Compact.next u h routes)
      (Compact.accounts (span u) (reserve h.board)) (Compact.routed (span u) h routes)
      (Compact.kept (span u) (reserve h.board) (h.reload sc u storage)) :=
  ⟨a.ready.direct.mounted, a.ready.present.even, a.ready.direct.price, a.ready.folios,
    a.ready.both, a.archived, a.escorts, fun k mk=>.inl (a.ready.direct.paid k mk)⟩

variable (a : RoundInvariant sc u s w routes storage)
include a

theorem RoundInvariant.present : Harvest.Present sc u s w :=
  ⟨a.mounted.st,a.mounted.free,a.even⟩

theorem RoundInvariant.diary : SignedDiary u s w (indexWords s w storage) :=
  ⟨a.mounted.stock.cab,a.season,
   a.prior.main.read a.mounted.st.escrow.toNetwork a.mounted.st.ports⟩

theorem RoundInvariant.cross (hit : s.desk.meet=some (i,j))
    (diff : s.desk.ancestorAt i≠s.desk.ancestorAt j) :
    (Harvest.signed s w (indexWords s w storage) i j).Renewal sc u routes storage :=
  a.diary.renewal a.present a.roots a.folios a.both a.prior a.escorts hit diff

theorem RoundInvariant.next (e : s.next=some z) :
    RoundInvariant sc u z (w.next s) (Stack.update s w routes) (updateVolume s w storage) := by
  have st := a.mounted.st
  have stock := a.mounted.stock
  have post := (st.next e).1
  have cab := stock.cab.next st e
  exact ⟨⟨post,st.freeNext a.mounted.free e,⟨cab,stock.vault.next st e,stock.prior.next st e,
    stock.mass.next st e⟩⟩, a.even,a.roots.next st e,a.folios.next st a.even stock.cab e,
    a.both.next st e,a.prior.next st stock.cab.top a.season e post cab,
    a.escorts.next st e,a.season.next st e⟩

theorem RoundInvariant.nextBasis (e : s.next=some z) : z.desk.shelf.B=s.desk.shelf.B :=
  (Journey.zero a.mounted.st e).basis

#print axioms Compact.Renewed.invariant
#print axioms RoundInvariant.present
#print axioms RoundInvariant.diary
#print axioms RoundInvariant.cross
#print axioms RoundInvariant.next
#print axioms RoundInvariant.nextBasis
end PortChart.Exit
