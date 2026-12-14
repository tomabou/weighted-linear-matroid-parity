import BoardPageRank
import BoardPageSource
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



open ParityBRUnique (holes)
open ParityBR (Match)

variable (kid : ∀l,Child w l k→∀i∈routes l, HasPage u s w l i)
  (all : RealPaths u s w k)
  (leads : ∀l,Child w l k→w.stalk l∈routes k→Lead s w k l)

include a
theorem vectorRead {m : Nat→Nat} (v : Vector sc u s w k i f)
    (mi : i∈L) (p : Slice u s w k L) (q : Match (w.wires s.desk) (holes L i) m) :
    f=digits s.desk.shelf.B (reals u w k L) := by
  have fee := p.code a.base a.slot a.docket a.even a.free mi q
  refine a.beam.chart.read v.packed ?_ (fun _ na=>v.good.zero na) ?_ v.fee fee rfl
  · intro d
    unfold digits
    split
    · exact .inr (.inl rfl)
    exact .inl rfl
  intro d no
  apply ite_eq_right
  intro h
  exact no ⟨(mem_reals.mp h).1,p.inner _ (p.realCount a.base a.slot h)⟩

include c
theorem grounded (p : Slice u s w k L)
    (occ : Occupies u w (w.stalk k::L)) (seen : w.stalk j∈L) :
    ∃d,Ground u w j d ∧ 2*d∈reals u w k L := by
  have mark := (p.selected c.key outer).mp (List.mem_cons_of_mem _ seen)
  obtain ⟨v,here,real,inside⟩ := occ _ ((p.selected c.key innerTip).mpr mark)
  have level := inside _ c.key (a.docket.both c.key).1
  obtain ⟨e,me,side⟩ := ParityTight.ends_iff.mp real
  obtain ⟨d,rfl⟩ := Page.labels a.even me
  have iv := mem_reals.mpr ⟨real,here⟩
  have near := (bothEnds me).1
  refine ⟨d,?_⟩
  rcases side with rfl|rfl
  · exact ⟨⟨near,level⟩,iv⟩
  exact ⟨⟨near,(a.base.escrow.real _ c.key _ me).trans level⟩,(p.whole me).mpr iv⟩

include kid
theorem avoids (mi : y∈routes k) (v : Vector sc u s w k y f)
    (off : ∀d,Ground u w j d→f d=0) (path : Witness u s w k y) :
    Avoids u s w k j y := by
  have nt := allowedTip a.base a.slot a.cab a.even a.free a.vault.strict kid ((a.spec _).mp mi)
  obtain ⟨L,my,p,occ,m,q⟩ := trim a.base a.slot a.cab nt path
  refine ⟨L,my,p,?_,m,q⟩
  intro seen
  obtain ⟨d,good,on⟩ := a.grounded c p occ seen
  have zero := off d good
  rw [a.vectorRead v my p q,digits,ite_eq_left on] at zero
  exact liveCoeff _ d zero

end Rotor
end Slice

#print axioms Slice.Rotor.avoids
end PortChart.Exit
