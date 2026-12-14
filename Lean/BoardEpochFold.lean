import BoardEpochCharts
import PortChartGaugeCarry
import PortChartPositionCarry
import PortCueFoldReady
namespace PortEpoch
open Lean.Grind ParityCode ParityPrice ParityMachine
open ForestLine.Executable PortChart PortChart.Exit
open PortChart.Exit.Reopen PortChart.Exit.Reopen.Gauge PortChart.Exit.Reopen.Gauge.Mixed
open PortAtlas (Cycle)
open PortChart.Exit.Sweeper (Pass Clear sweep order)
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {D : Job F P} {s z : Frontline F P} {w : Books P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {b c : Cycle F P}
  {i j k t r : Nat}


theorem passBoth {L:List Nat} (trail:Pass D.sc D.u w s L z) (d:Double s.desk.shelf w) :
    Double z.desk.shelf w := by
  induction trail with
  | stop => exact d
  | more v _ ih =>
    apply ih
    cases v with
    | skip => exact d
    | edit h _ key => exact d.scrub h key

theorem Charts.swept (h:Charts D s w routes storage)
    (trail:Pass D.sc D.u w s (order s) z) (fw:Forward z.desk z.mark)
    (anchor:Sweeper.Witness s) : Charts D z w routes storage := by
  have ⟨book,_,_,_,basis,_⟩:=trail.structural
  have root:Roots D.sc D.u z:=by
    unfold Roots;rw [book,basis];exact h.roots
  refine ⟨root,⟨h.folios.correspon.pass trail,?_,Stack.swept h.folios.stored trail⟩,
    passBoth (D:=D) trail h.both,h.prior.sweep trail,h.escorts,trail.cabinet h.cab,
    (trail.weather fw ⟨h.season,.inr anchor⟩).season,basis.trans h.basis⟩
  intro k m
  obtain ⟨Z,a⟩:=h.folios.indexed k m
  exact ⟨Z,positionedPass a m trail⟩

variable (phase:OpenPhase D.sc D.u s w) (clear:Clear s)
    (hit:s.desk.meet=some (i,j)) (same:s.desk.ancestorAt i=s.desk.ancestorAt j)
    (fresh:s.desk.shelf.Fresh (s.desk.tag (s.desk.indexedFork i j) t r))

include phase clear hit same fresh
theorem firstFence : Sweeper.Witness (s.fuseAt i j t r) := by
  have v:=phase.base.armed.ready.live
  have f:=v.forkRead hit same
  obtain ⟨p,stem⟩:=phase.base.plain.indexed v hit same
  have fuse:=(clear.structural phase hit same).1
  unfold Frontline.fuseAt
  dsimp only
  rw [fuse]
  exact Sweeper.Witness.fuse v hit f fresh stem _

theorem Charts.fold (h:Charts D s w routes storage) :
    Charts D (sweep (s.fuseAt i j t r)) (w.fuse s i j t r) (Stack.update s w routes)
      (writeVolume s w t storage) := by
  have next:=(phase.base.fuseAt hit same fresh).1
  have cab:=h.cab.fuseAt phase.base hit same fresh
  have basis:(s.fuseAt i j t r).desk.shelf.B=s.desk.shelf.B:=by
    unfold Frontline.fuseAt
    dsimp only
    rw [(clear.structural phase hit same).1]
    exact (ForestLine.Executable.Shelf.basis (s:=s.desk.shelf)
      (d:=s.desk.tag (s.desk.indexedFork i j) t r)).1
  have q:Charts D (s.fuseAt i j t r) (w.fuse s i j t r) (Stack.update s w routes)
      (writeVolume s w t storage):=
    ⟨h.roots.fuseAt phase.base fresh,h.folios.fuseAt phase.base phase.even h.cab hit same fresh,
      h.both.fuseAt phase.base hit same fresh,h.prior.fuseAt phase.base h.cab.top h.season hit same fresh next cab,
      h.escorts.fuseAt phase.base hit same fresh,cab,h.season.clip phase.base hit same fresh,basis.trans h.basis⟩
  have pass:=Sweeper.pass next (PortCue.calmFresh phase clear hit same fresh) (order (s.fuseAt i j t r))
  have forward:=(phase.base.fuseAt hit same fresh).2 phase.forward
  apply q.swept pass _ (firstFence phase clear hit same fresh)
  obtain ⟨book,keys,_⟩:=pass.structural
  unfold Forward
  rw [keys,book]
  exact forward


#print axioms Charts.fold
end PortEpoch
