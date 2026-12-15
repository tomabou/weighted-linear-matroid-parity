import BoardPageDonor
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityBud ParityConnectGate ParityPeelPass
  ForestLine.Executable
open ForestLine (Touch)
open Reopen Reopen.Gauge Reopen.Gauge.Heritage Reopen.Gauge.Mixed
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7100
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w : Books P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {h : Harvest F P}
  {k l i j x y : Nat} {L : List Nat}

open PortPivot ParityLayout ParityBridge PortChart.Street
open ParityPriceRead (Enc)
open PortController (grand)
open ForestLine (coeff)
open Slice (HasPage RealPages RealPaths ChildPaths)
open ParityRoute (small)
open ForestChain (Good)
namespace Slice
variable {r : Nat} {disc : Disc} {f g z : Nat→Int}



namespace Zone
variable (a : Zone sc u s w k disc) (c : Child w j k) (no : ¬Lead s w k j)
  (real : x∈ends (graph u)) (on : w.sets k x=true) (off : w.sets j x=false)
local notation "G" => (Ground u w k)
local notation "S" => (coeff s.desk.shelf.B)
local notation "ls" => (List.range (grand u))
local notation "U" => (2*j+1)
local notation "T" => (w.wires s.desk)



include a c no
theorem noBud (d : Child w l k) (path : Witness u s w k (w.stalk l)) : False := by
  by_cases eq : l=j
  · subst l
    exact no (budLead a.base a.slot a.cab c path)
  obtain ⟨L,mi,p,m,q⟩ := path
  obtain ⟨use,_,charge⟩ := a.beam.marked l d
  obtain ⟨f,t,price⟩ := a.beam.back a.docket a.slot use charge (a.docket.childDepth a.slot d)
  have fee := p.code a.base a.slot a.docket a.even a.free mi q
  have pack : Wheel.Packed S (digits s.desk.shelf.B (reals u w k L)) := by
    intro i
    unfold digits
    split
    · exact .inr (.inl rfl)
    exact .inl rfl
  have off (i : Nat) (no : ¬Ground u w k i) :
      digits s.desk.shelf.B (reals u w k L) i=0 := by
    apply ite_eq_right
    intro h
    exact no ⟨(mem_reals.mp h).1,p.inner _ (p.realCount a.base a.slot h)⟩
  have pay := a.beam.chart.read (t.span a.beam.chart) pack t.silent off price fee rfl
  have empty := a.sibling c no d eq
  apply a.beam.chart.rule.opposite use (a.beam.marked j c).1
    (show 2*l+1≠2*j+1 by omega) true
  intro i slot
  have gr := ((a.beam.marked j c).2.1 i).mp slot
  have z : f i=0 := by
    rw [pay]
    apply ite_eq_right
    intro m
    exact no (p.realLead a.base a.slot a.cab q a.double a.even a.free c
      (a.vault.strict _ c.key) (Heritage.childFree a.vault d _ c)
      (p.realCount a.base a.slot m) gr.1 gr.2)
  exact (empty i slot).trans (z.symm.trans ((t.agree (j:=2*j+1) (by omega)) i slot))

end Zone
end Slice

#print axioms Slice.Zone.noBud
end PortChart.Exit
