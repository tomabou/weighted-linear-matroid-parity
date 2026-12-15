import BoardPageNeutral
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




variable {m : Nat} (stock : Stack.Holds sc u s w routes)
  (d : Child w l k) (e : Child w m k)
  (ne : l≠m) (xi : w.sets l x=true) (yi : w.sets m y=true)
open Reopen.Gauge.Spine (depths)
open ParityProgressWitness (height)

include a d
theorem safe : w.sets l (tip w k)=false := by
  apply Bool.eq_false_iff.mpr
  intro on
  have h := ((shell a.base a.cab).shared a.slot d.key d.ne.symm).trans on
  exact Bool.false_ne_true ((a.base.escrow.stalk a.slot).2.2.symm.trans (d.below _ h))

include xi e ne yi
theorem apart : w.sets l y=false ∧ y≠w.stalk l := by
  refine ⟨Bool.eq_false_iff.mpr (fun q=>ne (d.unique a.vault.top.lam e q yi)),?_⟩
  intro eq
  subst y
  exact Bool.false_ne_true ((Heritage.childFree a.vault d _ e).symm.trans yi)

include c no stock
theorem noBridge (edge : (w.wires s.desk).edge x y) : False := by
  have ⟨lx,bo⟩ := a.apart d e ne xi yi
  have ⟨my,ao⟩ := a.apart e d ne.symm yi xi
  have left := a.forward c no stock d xi (e.below _ yi) lx bo edge
  have right := a.forward c no stock e yi (d.below _ xi) my ao (reverseEdge edge)
  apply a.impossible c left right
  have ext : OpenEdge w k x y := by
    intro n sub on
    have eq := d.unique a.vault.top.lam sub xi on
    subst n
    exact lx
  have eq := (sumSep (q₀:=w.q) (fun j mj=>shared (j:=j) a.slot a.docket a.cab
    (d.below _ xi) (e.below _ yi) ext mj)).symm.trans edge.2
  unfold H height depths
  grind only

omit e ne yi
theorem noTip (edge : (w.wires s.desk).edge x (tip w k)) : False := by
  obtain ⟨f,ok,miss,fee⟩ := a.forward c no stock d xi (a.docket.both a.slot).1
    (a.safe d) (Reopen.Gauge.separate a.vault a.slot d.key) edge
  have rev := reverseEdge edge
  have pvt : Pivot s.desk.shelf w k x := ⟨a.slot,d.below _ xi,rev.1,rev.2⟩
  rw [a.docket.full pvt] at fee
  refine a.chargedAt c ?_ (fun _ off=>ok.zero off) miss fee
  intro i
  by_cases flag : f i=0
  · exact .inl flag
  exact .inr (.inl (ok.used _ flag).2.2)

end Zone
end Slice

#print axioms Slice.Zone.noTip
end PortChart.Exit
