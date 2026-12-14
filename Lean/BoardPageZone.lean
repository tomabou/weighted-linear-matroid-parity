import BoardPageGauge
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




structure Zone (sc : Scalars P) (u : Input F P) (s : Frontline F P) (w : Books P)
    (k : Nat) (disc : Disc) : Prop where
  base : Station sc u s w
  vault : Vault sc u s.desk.shelf w
  even : u.m%2=0
  free : Free u s.desk s.mark
  double : Double s.desk.shelf w
  beam : Bearings sc u s.desk.shelf.B w k disc
  quiet : Reopen.Gauge.Quiet u s.desk.shelf.B w k
  slot : k∈w.cs
  real : ∀l∈w.cs,RealPaths u s w l

namespace Zone
variable (a : Zone sc u s w k disc) (c : Child w j k) (no : ¬Lead s w k j)
  (real : x∈ends (graph u)) (on : w.sets k x=true) (off : w.sets j x=false)
local notation "G" => (Ground u w k)
local notation "S" => (coeff s.desk.shelf.B)
local notation "ls" => (List.range (grand u))
local notation "U" => (2*j+1)
local notation "T" => (w.wires s.desk)



include a
theorem docket : Docket w := Docket.vault a.vault
theorem cab : Cabinet s w := ⟨a.vault.top,a.vault.secure⟩

theorem page {m : Nat→Nat} (ml : l∈w.cs) (p : Slice u s w l L) (mx : x∈L)
    (mat : ParityBR.Match (w.wires s.desk) (ParityBRUnique.holes L x) m)
    (rx : x∈ends (graph u)) :
    Rotor.Vector sc u s w l x (digits s.desk.shelf.B (reals u w l L)) := by
  have fee := p.code a.base ml a.docket a.even a.free mx mat
  refine ⟨⟨?_,?_,?_⟩,fee⟩
  · have yes := mem_reals.mpr (show x∈ends (graph u) ∧ x∈w.stalk l::L from
      ⟨rx,List.mem_cons_of_mem _ mx⟩)
    obtain ⟨e,me,side⟩ := ParityTight.ends_iff.mp rx
    obtain ⟨d,rfl⟩ := Page.labels a.even me
    have m₀ : 2*d∈reals u w l L := by
      rcases side with rfl|rfl
      · exact yes
      exact (p.whole me).mpr yes
    exact ⟨d,by rw [digits,ite_eq_left m₀];exact liveCoeff _ _⟩
  · intro d nz
    unfold digits at nz ⊢
    split
    next m =>
      have real₁ := (mem_reals.mp m).1
      have n := realBound a.even real₁
      exact ⟨⟨real₁,p.inner _ (p.realCount a.base ml m)⟩,List.mem_range.mpr (by omega),rfl⟩
    next h => exact False.elim (nz (ite_eq_right h))
  intro d
  unfold digits
  split
  · exact smallCoeff _ _
  decide

include c no real on off
theorem silent {b : Bool}
    (found : Reopen.Gauge.Identifies sc u s.desk.shelf.B w k disc x l b) (ne : l≠2*j+1) :
    disc.wheel.Agree G U (disc.wheel.side l b) (fun _=>0) := by
  obtain ⟨f,t,fee⟩ := found
  obtain ⟨L,mx,p,m,mat⟩ := a.real k a.slot x real on
  have v := a.page a.slot p mx mat real
  have eq := a.beam.chart.read (t.span a.beam.chart) v.packed t.silent
    (fun _ na=>v.good.zero na) fee v.fee rfl
  intro d slot
  have sub := ((a.beam.marked j c).2.1 d).mp slot
  rw [←t.agree ne d slot,eq]
  apply ite_eq_right
  intro q
  exact no (p.realLead a.base a.slot a.cab mat a.double a.even a.free c
    (a.vault.strict _ c.key) off (p.realCount a.base a.slot q) sub.1 sub.2)

end Zone
end Slice

#print axioms Slice.Zone.silent
end PortChart.Exit
