import BoardPageCrossing
import BoardPageArchive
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

structure Rotor (sc : Scalars P) (u : Input F P) (s : Frontline F P) (w : Books P)
    (routes : Nat→List Nat) (k r : Nat) (disc : Disc) : Prop where
  base : Station sc u s w
  vault : Vault sc u s.desk.shelf w
  even : u.m%2=0
  free : Free u s.desk s.mark
  double : Double s.desk.shelf w
  stock : Stack.Holds sc u s w routes
  beam : Bearings sc u s.desk.shelf.B w k disc
  quiet : Reopen.Gauge.Quiet u s.desk.shelf.B w k
  slot : k∈w.cs
  pivot : H w r-Reopen.Gauge.start w k= -(w.p (tip w k)+w.p (tip w k))
  donor : Heritage.Raw s.desk.shelf w routes k r
  spec : ∀x,x∈routes k ↔ Eligible s.desk.shelf w routes k r x

namespace Rotor
variable (a : Rotor sc u s w routes k r disc)
  (c : Child w j k) (adm : w.stalk j∈routes k)
  (on : w.sets j x=true) (out : w.sets k y=true ∧ w.sets j y=false ∧ y≠w.stalk j)
  (hit : (w.wires s.desk).edge x y)
local notation "G" => (Ground u w k)
local notation "S" => (coeff s.desk.shelf.B)
local notation "ls" => (List.range (grand u))
local notation "U" => (2*j+1)
local notation "T" => (w.wires s.desk)


include a
theorem docket : Docket w := Docket.vault a.vault
theorem cab : Cabinet s w := ⟨a.vault.top,a.vault.secure⟩

theorem raw (mi : i∈routes k) : Heritage.Raw s.desk.shelf w routes k i ∧ i≠r :=
  (eligibleRaw r).mp ((a.spec _).mp mi)

theorem wheel :
    disc.wheel.Registry (List.range (grand u)) (coeff s.desk.shelf.B) (Ground u w k)
      sc (Heritage.Raw s.desk.shelf w routes k)
      (fun i=>H w i-Reopen.Gauge.start w k) (disc.at u w k) :=
  a.beam.registry a.vault a.slot a.even a.quiet (fun j c=>(a.stock j c.key).1)

theorem charged : Enc sc (H w r-Reopen.Gauge.start w k)
    (ParityRoute.code disc.wheel.total (List.range (grand u))) := by
  rw [a.pivot]
  exact a.beam.total

include c adm
theorem backside :
    ∃f,disc.wheel.Trace (List.range (grand u)) (coeff s.desk.shelf.B) (Ground u w k)
      (2*j+1) false f ∧
      Enc sc (H w (w.stalk j)-Reopen.Gauge.start w k)
        (ParityRoute.code f (List.range (grand u))) := by
  obtain ⟨use,_,fee⟩ := a.beam.marked _ c
  exact a.beam.back a.docket a.slot use fee (a.docket.childDepth a.slot c)

theorem regular : disc.wheel.Simple (Ground u w k) (coeff s.desk.shelf.B) (2*j+1) := by
  obtain ⟨_,_,start⟩ := a.beam.chart.origin
  obtain ⟨m,d,u₀,face⟩ := a.wheel.chosen a.donor a.charged
  obtain ⟨f,t,price⟩ := a.backside c adm
  have back : disc.at u w k (w.stalk j) (2*j+1) false := by
    unfold Disc.at
    rw [ite_eq_right (show ¬(2*j+1)%2=0 by omega)]
    exact .inl ⟨j,c,rfl,.inr ⟨rfl,rfl⟩⟩
  have act := a.raw adm
  exact t.regular a.beam.chart.rule start face
    (a.wheel.different act.1 a.donor act.2 back u₀ price a.charged) rfl

end Rotor
end Slice

#print axioms Slice.Rotor.regular
end PortChart.Exit
