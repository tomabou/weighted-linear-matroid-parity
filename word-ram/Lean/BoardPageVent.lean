import BoardPageDial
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



end Rotor

/-- A tight contact between a child interior and the remainder of its
parent, excluding the child's own bud. No terminal visibility is assumed. -/
def Lead (s : Frontline F P) (w : Books P) (k j : Nat) : Prop :=
  ∃ x y,w.sets j x=true ∧ w.sets j y=false ∧ y≠w.stalk j ∧ w.sets k y=true ∧
    (w.wires s.desk).edge x y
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

open ParityProgressWitness (height)
open ParityShieldPort (depth)
open Reopen.Gauge.Spine (depths)

include a c on out
theorem far : OpenEdge w k x y := by
  intro l b yes
  have eq := c.unique a.vault.top.lam b on yes
  subst l
  exact out.2.1

include hit
theorem exposedLeft : x∈routes j := by
  refine (a.stock j c.key).2 x on ⟨y,?_,hit.1⟩
  apply Bool.eq_false_iff.mpr
  intro yes
  exact (Reopen.cabin_iff.mp yes).elim
    (fun e=>Bool.false_ne_true (out.2.1.symm.trans e)) out.2.2

theorem rawLeft : Heritage.Raw s.desk.shelf w routes k x := by
  have mkx := c.below _ on
  refine ⟨a.vault.scope _ a.slot x mkx,mkx,?_,?_⟩
  · intro eq
    subst x
    have p := ((shell a.base a.cab).shared a.slot c.key c.ne.symm).trans on
    exact Bool.false_ne_true ((a.base.escrow.stalk a.slot).2.2.symm.trans (c.below _ p))
  intro l b yes
  have eq := c.unique a.vault.top.lam b on yes
  subst l
  exact a.exposedLeft c on out hit

theorem rawRight (nt : y≠tip w k) : Heritage.Raw s.desk.shelf w routes k y := by
  refine ⟨a.vault.scope _ a.slot y out.1,out.1,nt,?_⟩
  intro l b yes
  refine (a.stock l b.key).2 y yes ⟨x,?_,Or.symm hit.1⟩
  apply Bool.eq_false_iff.mpr
  intro e
  rcases Reopen.cabin_iff.mp e with same|same
  · exact Bool.false_ne_true (((a.far c on out).swap _ b yes).symm.trans same)
  subst x
  exact Bool.false_ne_true ((Heritage.childFree a.vault b _ c).symm.trans on)

theorem price :
    H w x+H w y= -(depths w (tip w k)+depths w (tip w k)) := by
  have eq := (sumSep (q₀:=w.q) (fun j mj=>shared (j:=j) a.slot a.docket a.cab
    (c.below _ on) out.1 (a.far c on out) mj)).symm.trans hit.2
  unfold H height depths
  grind only

theorem right (nt : y≠tip w k) : y∈routes k := by
  apply (a.spec _).mpr
  apply (eligibleRaw _).mpr
  refine ⟨a.rawRight c on out hit nt,?_⟩
  intro e
  have ne : x≠r := by
    intro ex
    have eq := ex.trans e.symm
    rw [eq] at on
    exact Bool.false_ne_true (out.2.1.symm.trans on)
  have left := (a.spec _).mpr ((eligibleRaw _).mpr ⟨a.rawLeft c on out hit,ne⟩)
  apply notTip a.docket a.slot (a.stock _ a.slot) left
  have eq := a.price c on out hit
  have old := a.pivot
  rw [←a.docket.fromTip a.slot] at old
  unfold H height depths at *
  grind only

theorem splitPrice :
    H w (w.stalk j)-Reopen.Gauge.start w k=
      (H w x-Reopen.Gauge.start w j)+(H w y-Reopen.Gauge.start w k) := by
  have eq := a.price c on out hit
  unfold Reopen.Gauge.start
  rw [a.docket.childDepth a.slot c]
  change H w (bud w j)-_=_
  grind only

end Rotor
end Slice

#print axioms Slice.Rotor.splitPrice
end PortChart.Exit
