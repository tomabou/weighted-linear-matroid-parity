import BoardPageEdge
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


theorem flipped (q : Match M (holes L i) m) (mx : holes L i x)
    (ext : OpenEdge w k x (m x)) : OpenEdge w k (m x) (m (m x)) := by
  rw [q.inv _ mx]
  exact ext.swap

include p h mk cab mi q both even free occ N pivot pick paid stock
theorem ordinary (mx : holes L i x) (ext : OpenEdge w k x (m x)) (mr : m x≠r) (nr : n x≠r) :
    m x=n x := by
  have ext' := p.stable h mk cab q both paid stock mi N mx ext
  have a := p.classOf h mk cab q both even free occ paid stock pick (q.maps _ mx)
    (flipped q mx ext)
  have b := p.classOf h mk cab N both even free occ paid stock pick (N.maps _ mx)
    (flipped N mx ext')
  have d₀ := docket h cab
  have e := openPrice mk cab pivot d₀ (p.inner _ mx.1) (p.inner _ (q.maps _ mx).1)
    ext (q.edge _ mx).2
  have f := openPrice mk cab pivot d₀ (p.inner _ mx.1) (p.inner _ (N.maps _ mx).1)
    ext' (N.edge _ mx).2
  apply byHeight d₀ mk (stock _ mk) (a.imp_right (fun a=>a.resolve_right mr))
    (b.imp_right (fun b=>b.resolve_right nr))
  grind only

theorem exception (mx : holes L i x) (ext : OpenEdge w k x (m x)) (mr : m x=r) : m x=n x := by
  by_cases eq : m x=n x
  · exact eq
  have nr : m (n x)≠r := by
    intro same
    have z := congrArg m (mr.trans same.symm)
    rw [q.inv _ mx,q.inv _ (N.maps _ mx)] at z
    exact N.non _ mx z
  have ne : n (n x)≠r := by
    rw [N.inv _ mx,←mr]
    exact q.non _ mx
  have ext' := p.stable h mk cab q both paid stock mi N mx ext
  have mm := p.stable h mk cab N both paid stock mi q (N.maps _ mx) (flipped N mx ext')
  have back := p.ordinary h mk cab mi q both even free occ N pivot pick paid stock
    (N.maps _ mx) mm nr ne
  have z := congrArg m back
  rw [q.inv _ (N.maps _ mx),N.inv _ mx] at z
  exact z.symm

theorem external (mx : holes L i x) (ext : OpenEdge w k x (m x)) : m x=n x := by
  by_cases mr : m x=r
  · exact p.exception h mk cab mi q both even free occ N pivot pick paid stock mx ext mr
  by_cases nr : n x=r
  · exact (p.exception h mk cab mi N both even free occ q pivot pick paid stock mx
      (p.stable h mk cab q both paid stock mi N mx ext) nr).symm
  exact p.ordinary h mk cab mi q both even free occ N pivot pick paid stock mx ext mr nr

#print axioms external
end Slice
end PortChart.Exit
