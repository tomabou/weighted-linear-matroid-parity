import PortWalkPath
import PortFreshLaunch

/-! Actual initial shot, active labels, chart and bank satisfy the
same invariant used by mixed-slot pivot exchange. -/
namespace PortFreshBank.Opened
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortRoster (Layout Encoded Roster Shows)
open PortChart.Replay (Untouched hop jumped hopRun)
open PortPivot (Bid)
open PortBill (physical lines)
open PortFreshPairs (quota queue clear)
open ParityPriceDigits (count)
open StencilPort (header)
open TensorBlocks (Table)

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {F P : Type} {u : Input F P} {t : Table} {d : Bid} {x y z : Ctrl F P}
    {i j p n : Nat} {R C xs : List Nat} {r : Roster}

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]


open PortLaunch (Sorted desk)
open PortPivot (phase2)
open PortRoster.Merge (Raw orderBound)
open PortOuterDebit (record)
open ForestLine.Executable (Shelf)
variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P}

def schedule (h : Opened t D z) : PortPivotTickets.Table D.u.m D.u.n h.sorted.log :=
  PortOuterDebit.schedule D.u.m D.u.n (phase2 D.u D.d).M h.sorted.sample.shot
    (PortLaunch.canonicalAxes D).1

theorem unused (h : Opened t D z) : h.schedule.exchange.rows.length=0 := rfl

theorem prepared (h : Opened t D z) :
    PortWalkPath.Prepared t D.u D.d (initialLabels D.u (phase2 D.u D.d).B) h.sorted.log
      (FiveStore.initial (phase2 D.u D.d).M) z
      (PortRoster.initial (phase2 D.u D.d).B (phase2 D.u D.d).N)
      h.sorted.sample.s (queue D.N (lines D.u.m D.u.n) (desk D.u D.sc t z).shelf.axes)
      h.schedule.record := by
  refine ⟨h.chart,h.loaded,?_,?_⟩
  · have p : (List.range (PortController.span D.u)).Perm (desk D.u D.sc t z).shelf.axes := by
      rw [h.sorted.panel]
      simpa only [Shelf.axes,Shelf.rows,Shelf.cols,List.append_nil] using PortLaunch.partition D
    refine Meter.launch (desk D.u D.sc t z) ?_ (List.length_take_le _ _)
    rw [←p.length_eq,List.length_range]
    have e := D.even
    unfold PortController.span lines Input.n
    omega
  intro i _ j _
  change (desk D.u D.sc t z).shelf.M i j=_
  rw [h.sorted.panel,FiveStore.initial_exact]

#print axioms unused
#print axioms prepared
end PortFreshBank.Opened
