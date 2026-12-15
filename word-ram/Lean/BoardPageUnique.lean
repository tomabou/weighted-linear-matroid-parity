import BoardPageOuter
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


include h mk cab both even free pivot pick paid stock kid keep
theorem unique (v : Clean u s w k i) : HasPage u s w k i := by
  obtain ⟨L,mi,p,occ,m,q⟩ := v
  refine ⟨L,mi,p,occ,m,q,?_⟩
  intro n N x mx
  by_cases ext : OpenEdge w k x (m x)
  · exact (p.external h mk cab mi q both even free occ N pivot pick paid stock mx ext).symm
  apply Classical.byContradiction
  intro neq
  apply ext
  intro j child on
  have seen₁ := p.descSeen h mk child.key child.below mx.1 on
  apply Bool.eq_false_iff.mpr
  intro yes
  exact neq (p.internal h mk cab child.key seen₁ (paid j child.key) mi q both
    (stock _ child.key) even free occ N (kid j child) (keep j child) mx on yes).symm

theorem fromMatch (nt : Untipped w i) (v : Witness u s w k i) : HasPage u s w k i :=
  unique h mk cab both even free pivot pick paid stock kid keep (trim h mk cab nt v)

omit keep in
theorem eligible (e : Eligible s.desk.shelf w routes k r i) (nt : Untipped w i)
    (v : Witness u s w k i) : HasPage u s w k i :=
  fromMatch h mk cab both even free pivot pick paid stock kid
    (fun j c on=>kid j c _ (e.2.2.2.2 _ c on)) nt v

omit mk cab both even free pivot pick paid stock kid keep in
theorem untippedReal (mv : i∈ends (graph u)) : Untipped w i := by
  intro j mj eq
  exact noMark h mj mv (eq.symm ▸ innerTip)

omit mk cab both even free pivot pick paid stock kid keep in
theorem untippedBud (mj : j∈w.cs) : Untipped w (w.stalk j) := by
  intro l ml eq
  have same := oneMark h mj ml outer (eq.symm ▸ innerTip)
  subst l
  have room := h.escrow.stalk mj
  have inside := h.escrow.tipData mj
  exact Bool.false_ne_true (room.2.2.symm.trans (eq.symm ▸ inside.2))

#print axioms unique
#print axioms fromMatch
end Slice
end PortChart.Exit
