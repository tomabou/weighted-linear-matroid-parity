import BoardPageVector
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



/-- Number of nonzero signed line digits, independent of the current orientation. -/
def mass (xs : List Nat) (f : Nat→Int) :=
  (xs.filter fun i=>decide (f i≠0)).length

theorem strictMass (xs : List Nat) (f g : Nat→Int)
    (sub : ∀i∈xs,g i≠0→f i≠0) :
    mass xs g≤mass xs f ∧ ((∃i∈xs,f i≠0 ∧ g i=0) → mass xs g<mass xs f) := by
  induction xs with
  | nil => simp [mass]
  | cons j xs ih =>
    have step := ih (fun _ h=>sub _ (List.mem_cons_of_mem _ h))
    have cur := sub _ List.mem_cons_self
    have eq (z : Nat→Int) : mass (j::xs) z = mass xs z + (if z j=0 then 0 else 1) := by
      by_cases h : z j=0 <;> simp [mass,h]
    rw [eq,eq]
    constructor
    · split <;> split <;> omega
    rintro ⟨i,mi,nz,off⟩
    rcases List.mem_cons.mp mi with rfl|m
    · rw [ite_eq_left off,ite_eq_right nz]
      omega
    have strict := step.2 ⟨i,m,nz,off⟩
    split <;> split <;> omega

include a c on out hit
theorem relation (p : Vector sc u s w k (w.stalk j) f)
    (q : Vector sc u s w k y g) (t : Vector sc u s w j x z) :
    ∀d∈ls,f d-g d=z d := by
  have eq : ParityRoute.code f ls=ParityRoute.code z ls+ParityRoute.code g ls := by
    apply ParityPriceDigits.inject sc
    have sum := ParityPriceRead.add sc t.fee q.fee
    rw [←p.fee,←sum,a.splitPrice c on out hit]
  have same : ParityRoute.code f ls-ParityRoute.code g ls=
      ParityRoute.code z ls-ParityRoute.code (fun _=>0) ls := by
    rw [eq,PortChartRebase.zeroCode]
    omega
  intro d md
  have red := ParityRoute.recover p.good.small q.good.small t.good.small
    (show small (fun _ : Nat=>0) from fun _=>by change -2≤(0:Int) ∧ (0:Int)≤2;decide) _ same d md
  omega

include adm
/-- The exterior endpoint occupies no coordinate of the child and has
strictly fewer real-line digits than the omitted child bud. -/
theorem descent (mi : y∈routes k) (p : Vector sc u s w k (w.stalk j) f)
    (q : Vector sc u s w k y g) :
    (∀d,Ground u w j d→g d=0) ∧ mass ls g<mass ls f := by
  obtain ⟨z,t⟩ := a.vector c.key (a.exposedLeft c on out hit)
  have eq := a.relation c on out hit p q t
  obtain ⟨d,nz⟩ := t.good.live
  obtain ⟨gr,md,_⟩ := t.good.used d nz
  have mismatch : f d≠g d := by have := eq d md;omega
  have off : ∀i,Ground u w j i→g i=0 := by
    rcases a.outside c adm out mi q with blank|full
    · exact blank
    exact False.elim (mismatch ((a.totalInside c adm p _ gr).trans (full _ gr).symm))
  refine ⟨off,(strictMass _ _ _ ?_).2 ⟨d,md,?_,off d gr⟩⟩
  · intro i h pos
    have z0 : z i=0 := Classical.byContradiction fun n=>pos (off _ (t.good.used _ n).1)
    have := eq i h
    omega
  have := off d gr
  omega

end Rotor
end Slice

#print axioms Slice.Rotor.descent
end PortChart.Exit
