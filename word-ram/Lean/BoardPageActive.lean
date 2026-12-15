import BoardPageUnique
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ForestLine.Executable PortPivot
open ForestLine (Touch)
variable {F P : Type} [Field F] [IntModule P] [LE P]
  {sc : Scalars P} {u : Input F P} {s z : Frontline F P} {w : Books P}
  {i j k t b r x y : Nat} {L : List Nat} {routes : Nat→List Nat}
  {storage : Nat→Nat→List Nat}
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
set_option linter.unusedSectionVars false

open ParityLayout ParityConnectGate ParityPeelPass ParityBRUnique ParityBR
  ParityOptimal ParityShieldTerm ParityShieldDet ParityShieldPort ParityProgressWitness
open Reopen (H tip)
open Reopen.Gauge (start ancestorPay Docket)
variable [DecidableEq F] [DecidableLE P] {m : Nat→Nat} {K : List Nat}

open ParityProgressShape (gap)
namespace Slice
variable (p : Slice u s w k L) (h : Station sc u s w)
  (mk : k∈w.cs) (d : Docket w)
local notation "Y" => (w.stalk k::L)

variable {l : Nat} (cab : Cabinet s w)
set_option linter.unusedSimpArgs false

open Reopen.Gauge (Settled exposed)
open Reopen.Gauge.Heritage (Child)
open Reopen (cabin cabin_iff)
variable [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {r₁ r₂ z₁ z₂ : Nat} {n : Nat→Nat}
  (mj : j∈w.cs) (seen : (w.link j).1∈w.stalk k::L)
local notation "M" => (w.wires s.desk)
local notation "R" => (L.filter (w.sets j))
set_option maxHeartbeats 3600000

variable (pos : 0<w.q j) (mi : i∈L) (q : Match (w.wires s.desk) (holes L i) m)
  (both : Double s.desk.shelf w) (live : Settled sc u s.desk.shelf w routes j)


variable (even : u.m%2=0) (free : Free u s.desk s.mark)
  (occ : Occupies u w (w.stalk k::L)) (N : Match (w.wires s.desk) (holes L i) n)

open Reopen.Gauge (Pivot)
open Reopen.Gauge.Spine (depths)
open Reopen.Gauge.Heritage (Eligible)
variable {g : ForestLine.Executable.Shelf F}
  (pivot : Pivot g w k r) (pick : ∀ x, Eligible s.desk.shelf w routes k r x→x∈routes k)
  (paid : w.paidAll) (stock : ∀j∈w.cs, Settled sc u s.desk.shelf w routes j)

variable (kid : ∀j,Child w j k→∀x∈routes j, HasPage u s w j x)
  (keep : ∀j,Child w j k→w.sets j i=true→HasPage u s w j i)


include h mk cab even free paid
theorem cleanTip (v : Clean u s w k i) : Untipped w i := by
  obtain ⟨L,mi,p,occ,m,q⟩ := v
  intro j mj eq
  have d₀ := docket h cab
  have on : w.sets j i=true := eq.symm ▸ (d₀.both mj).1
  have sub := d₀.below mj mk (eq ▸ p.inner _ mi)
  have seen := p.descSeen h mk mj sub mi on
  exact (p.subSlice h mk cab mj seen).notOwnTip h mj d₀ (List.mem_filter.mpr ⟨mi,on⟩)
    (p.selfReduced h mk cab mj seen (paid _ mj) q on mi) even free
    (p.occSub h mk occ cab mj seen) eq

theorem validTip (v : HasPage u s w k i) : Untipped w i := by
  obtain ⟨L,mi,p,occ,m,q,_⟩ := v
  exact cleanTip h mk cab even free paid ⟨L,mi,p,occ,m,q⟩

include kid
theorem allowedTip (e : Eligible s.desk.shelf w routes k r i) : Untipped w i := by
  intro j mj eq
  have sub := (docket h cab).below mj mk (eq ▸ e.2.1)
  have ne : j≠k := by rintro rfl;exact e.2.2.1 eq
  obtain ⟨l,c,lo⟩ := canopy mk (docket h cab) cab mj sub ne
  have on : w.sets l i=true := eq.symm ▸ lo _ ((docket h cab).both mj).1
  exact validTip h c.key cab even free paid (kid _ c _ (e.2.2.2.2 _ c on)) j mj eq

include both pivot stock
theorem active (spec : ∀x,x∈routes k ↔ Eligible s.desk.shelf w routes k r x)
    (mi : i∈routes k) (v : Witness u s w k i) : HasPage u s w k i := by
  have e := (spec _).mp mi
  exact eligible h mk cab both even free pivot (fun x=>(spec x).mpr) paid stock kid e
    (allowedTip h mk cab even free paid kid e) v

#print axioms active
end Slice
end PortChart.Exit
