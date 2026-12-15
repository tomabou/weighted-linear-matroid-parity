import BoardLibrary
import PortChartDocket
import ParityShieldPrice
/-! A per-cut paired set may sit inside an ancestor. Its odd-count
identity therefore differs from a whole global visit by precisely
the membership of its outer stalk. -/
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

structure Slice (u : Input F P) (s : Frontline F P) (w : Books P) (k : Nat)
    (L : List Nat) : Prop where
  nd : (w.stalk k::L).Nodup
  axis : L⊆s.desk.shelf.axes
  inner : ∀ j∈L,w.sets k j=true
  real : ∀ e∈graph u,e.1∈w.stalk k::L ↔ e.2∈w.stalk k::L
  saved : ∀ j∈w.cs, ((w.link j).1∈w.stalk k::L ↔ (w.link j).2∈w.stalk k::L) ∧
    ∀ x∈w.stalk k::L,w.sets j (w.stalk k)=false → w.sets j x=true →
      (w.link j).1∈w.stalk k::L

namespace Slice
variable (p : Slice u s w k L) (h : Station sc u s w)
  (mk : k∈w.cs) (d : Docket w)
local notation "Y" => (w.stalk k::L)

theorem ofVolume (v : Volume u s.desk w i (w.stalk k) L)
    (a : ∀x∈L,w.sets k x=true) : Slice u s w k L :=
  ⟨v.nd,v.axis,a,v.real,v.saved⟩

include p h mk
theorem allAxes : (w.stalk k::L)⊆s.desk.shelf.axes := by
  intro x m
  rcases List.mem_cons.mp m with e|m
  · exact e.symm ▸ (h.escrow.stalk mk).1
  exact p.axis m

theorem parity (mj : j∈w.cs) :
    pop (w.sets j) (w.stalk k::L)%2=if (w.link j).1∈w.stalk k::L then 1 else 0 := by
  let net := h.escrow.toNetwork
  let g := h.armed.ready.table
  let M := fun i=>if i∈Y then w.sets j i else false
  have real : ∀ e∈graph u,M e.1=M e.2 := by
    intro e me
    simp only [M,p.real _ me,net.real j mj _ me]
  rw [counted p.nd (p.allAxes h mk) g.sparse.1,pop_perm _ net.layout.order,
    ParityOptimal.pop_append,←pop_perm _ g.part]
  have ordinary := crossing_parity M (graph u)
  rw [no_cross M _ real] at ordinary
  have dummy := crossing_parity M w.ds
  split
  · rename_i seen
    have own : ∀ r∈w.cs,M (w.link r).1≠M (w.link r).2 ↔ j=r := by
      intro r mr
      have both := (p.saved r mr).1
      by_cases yes : (w.link r).1∈Y
      · simpa only [M,ite_eq_left yes,ite_eq_left (both.mp yes)] using net.own j mj r mr
      have ne : j≠r := fun e=>yes (e ▸ seen)
      have off := mt both.mpr yes
      simp only [M,ite_eq_right off,ite_eq_right yes,ne_eq,ne,not_true_eq_false]
    rw [Books.ds,own_dummy _ _ _ _ net.unique mj own] at dummy
    change (pop M _+pop M (ends (w.cs.map w.link)))%2=1
    omega
  rename_i none
  have own : ∀ e∈w.ds,M e.1=M e.2 := by
    intro e me
    obtain ⟨r,mr,rfl⟩ := List.mem_map.mp me
    by_cases yes : (w.link r).1∈Y
    · have eq : w.sets j (w.link r).1=w.sets j (w.link r).2 :=
        Classical.byContradiction (fun ne=>none (((net.own _ mj _ mr).mp ne).symm ▸ yes))
      simp only [M,ite_eq_left yes,ite_eq_left ((p.saved _ mr).1.mp yes),eq]
    simp only [M,ite_eq_right yes,ite_eq_right (mt (p.saved _ mr).1.mpr yes)]
  rw [no_cross M _ own] at dummy
  change (pop M _+pop M (ends w.ds))%2=0
  omega

omit h in
theorem anc (a : Docket w) (mj : j∈w.cs) (on : w.sets j (w.stalk k)=true) :
    (w.link j).1∉w.stalk k::L := by
  have ne : j≠k := by
    rintro rfl
    exact Bool.false_ne_true ((a.both mk).2.1.symm.trans on)
  have same : w.sets j (w.stalk k)=w.sets j (tip w k) :=
    Classical.byContradiction (fun neq=>ne ((a.door mk mj).mp neq))
  have all : ∀ x∈Y,w.sets j x=true := by
    intro x mx
    rcases List.mem_cons.mp mx with rfl|m
    · exact on
    exact a.below mk mj (same.symm.trans on) x (p.inner _ m)
  intro yes
  exact ((a.own _ mj _ mj).mpr rfl)
    ((all _ yes).trans (all _ ((p.saved _ mj).1.mp yes)).symm)

include d
theorem count (mj : j∈w.cs) :
    pop (w.sets j) L%2=(if (w.link j).1∈w.stalk k::L then 1 else 0)+
      (w.sets j (w.stalk k)).toNat := by
  have e := p.parity h mk mj
  rw [pop] at e
  cases yes : w.sets j (w.stalk k) with
  | false => rw [yes] at e;simpa [yes] using e
  | true =>
    rw [ite_eq_right (p.anc mk d mj yes)]
    rw [yes,ite_eq_right (p.anc mk d mj yes)] at e
    simp only [Bool.toNat_true] at e ⊢
    omega

theorem odd (mj : j∈w.cs) (mi : i∈L) (on : w.sets j i=true) :
    pop (w.sets j) L%2=1 := by
  rw [p.count h mk d mj]
  cases yes : w.sets j (w.stalk k) with
  | false => rw [ite_eq_left ((p.saved _ mj).2 i (List.mem_cons_of_mem _ mi) yes on)];rfl
  | true => rw [ite_eq_right (p.anc mk d mj yes)];rfl

#print axioms odd
end Slice
end PortChart.Exit
