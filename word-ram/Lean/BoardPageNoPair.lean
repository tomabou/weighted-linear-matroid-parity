import BoardPageMateOnly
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



open Reopen.Gauge.Spine (depths)
variable {m : Nat}
theorem totalFor {σ : Nat→Int} (b : small σ)
    (p : Wheel.Packed σ f) (q : Wheel.Packed σ g) (r : Wheel.Packed σ z)
    (axes : List Nat)
    (eq : ParityRoute.code f axes+ParityRoute.code g axes=ParityRoute.code z axes)
    (mi : i∈axes) : f i+g i=z i := by
  induction axes with
  | nil => contradiction
  | cons j js ih =>
    rw [ParityRoute.code,ParityRoute.code,ParityRoute.code] at eq
    have bounds (ξ : Nat→Int) (pack : Wheel.Packed σ ξ) : -4≤ξ j ∧ ξ j≤4 := by
      have := b j
      have := pack j
      omega
    have f₁ := bounds f p
    have g₁ := bounds g q
    have z₁ := bounds z r
    rcases List.mem_cons.mp mi with rfl|mi
    · omega
    exact ih (by omega) mi

include a c no
theorem backFull (d : Child w l k)
    (slot : disc.wheel.Slot G U i) :
    ∃f,Wheel.Packed S f ∧ f i=disc.wheel.total i ∧
      Enc sc (H w (w.stalk l)-Reopen.Gauge.start w k) (ParityRoute.code f ls) := by
  obtain ⟨use,_,charge⟩ := a.beam.marked l d
  obtain ⟨f,t,price⟩ := a.beam.back a.docket a.slot use charge (a.docket.childDepth a.slot d)
  refine ⟨f,t.span a.beam.chart,?_,price⟩
  by_cases eq : l=j
  · subst l;exact t.internal rfl i slot
  have ne : 2*l+1≠2*j+1 := by omega
  have own : disc.wheel.own i≠2*l+1 := fun q=>ne (q.symm.trans slot.2)
  have empty := a.sibling c no d eq i slot
  have add := a.beam.chart.rule.sum _ use true i own
  rw [t.external _ own]
  simpa only [empty,Int.zero_add,Bool.not_true] using add

theorem noPair (d : Child w l k) (e : Child w m k)
    (sum : sep w.sets w.q w.cs (w.stalk l) (w.stalk m)=w.p (w.stalk l)+w.p (w.stalk m)) :
    False := by
  have on (l : Nat) (d : Child w l k) : w.sets k (w.stalk l)=true :=
    (shell a.base a.cab).inside d.key a.slot d.ne d.below (cabin_iff.mpr (.inr rfl))
  have ext : OpenEdge w k (w.stalk l) (w.stalk m) := by
    intro n sub _
    exact Heritage.childFree a.vault e n sub
  have eq := (sumSep (q₀:=w.q) (fun j mj=>shared (j:=j) a.slot a.docket a.cab
    (on _ d) (on _ e) ext mj)).symm.trans sum
  have pay : (H w (w.stalk l)-Reopen.Gauge.start w k)+
      (H w (w.stalk m)-Reopen.Gauge.start w k)= -(w.p (tip w k)+w.p (tip w k)) := by
    rw [←a.docket.fromTip a.slot]
    unfold H ParityProgressWitness.height
    grind only
  obtain ⟨i,slot,bill,nz⟩ := a.beam.chart.rule.odd _ (a.beam.marked _ c).1
  obtain ⟨f,fx,u₁,px⟩ := a.backFull c no d slot
  obtain ⟨g,gy,u₂,py⟩ := a.backFull c no e slot
  have code : ParityRoute.code f ls+ParityRoute.code g ls=ParityRoute.code disc.wheel.total ls := by
    apply ParityPriceDigits.inject sc
    have both := ParityPriceRead.add sc px py
    rw [←both,←a.beam.total,pay]
  have q := totalFor a.beam.chart.signs fx gy a.beam.chart.span _ code
    (a.beam.chart.rule.scope i slot.1)
  omega

end Zone
end Slice

#print axioms Slice.Zone.noPair
end PortChart.Exit
