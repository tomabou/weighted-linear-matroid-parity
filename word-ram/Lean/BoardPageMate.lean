import BoardPageScene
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



namespace Scene
variable (a : Scene sc u s w routes k disc) (c : Child w j k)
  (d : Child w l k) (ne : j≠l) (xi : w.sets j x=true) (yi : w.sets l y=true)
  (xy : (w.wires s.desk).edge x y)
  {u₀ : Nat} (on : w.sets k u₀=true) (off : w.sets j u₀=false) (different : u₀≠w.stalk j)
  (xz : (w.wires s.desk).edge x u₀)
local notation "G" => (Ground u w k)
local notation "S" => (coeff s.desk.shelf.B)
local notation "ls" => (List.range (grand u))
local notation "U" => (2*j+1)
local notation "T" => (w.wires s.desk)
open Reopen.Gauge.Spine (depths)
open ParityProgressWitness (height)



include a c xi
theorem heightSum (inside : w.sets k y=true) (outside : w.sets j y=false)
    (edge : (w.wires s.desk).edge x y) :
    H w x+H w y= -(depths w (tip w k)+depths w (tip w k)) := by
  have ext : OpenEdge w k x y := by
    intro n sub on
    have eq := c.unique a.vault.top.lam sub xi on
    subst n
    exact outside
  have q := (sumSep (q₀:=w.q) (fun j mj=>shared (j:=j) a.slot a.docket a.cab
    (c.below _ xi) inside ext mj)).symm.trans edge.2
  unfold H height depths
  grind only

theorem rawOther (inside : w.sets k y=true) (outside : w.sets j y=false)
    (edge : (w.wires s.desk).edge x y) (nt : y≠tip w k) :
    Heritage.Raw s.desk.shelf w routes k y := by
  refine ⟨a.vault.scope _ a.slot _ inside,inside,nt,?_⟩
  intro m b ym
  have no : w.sets m x=false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    have eq := c.unique a.vault.top.lam b xi yes
    subst m
    exact Bool.false_ne_true (outside.symm.trans ym)
  refine (a.stock m b.key).2 _ ym ⟨x,?_,edge.1.symm⟩
  apply Bool.eq_false_iff.mpr
  intro e
  rcases cabin_iff.mp e with same|same
  · exact Bool.false_ne_true (no.symm.trans same)
  subst x
  exact Bool.false_ne_true ((Heritage.childFree a.vault b _ c).symm.trans xi)

theorem present (outside : w.sets j y=false)
    (other : y≠w.stalk j) (edge : (w.wires s.desk).edge x y) :
    (H w x-Reopen.Gauge.start w k).aux≠0 := by
  have live := (a.stock _ c.key).2 _ xi
    ⟨y,by simp [cabin,outside,show y≠Reopen.bud w j from other],edge.1⟩
  obtain ⟨f,tr,p⟩ := a.beam.markedAt a.docket a.slot a.even c (a.stock _ c.key).1 live
  exact PortChartRebase.nonzero (tr.good a.beam.chart.rule (smallCoeff _)
    (by intro;contradiction)) p

include d ne yi xy
theorem distinct :
    w.sets j y=false ∧ y≠w.stalk j ∧ w.sets l x=false ∧ x≠w.stalk l := by
  refine ⟨Bool.eq_false_iff.mpr (fun q=>ne (c.unique a.vault.top.lam d q yi)),?_,
    Bool.eq_false_iff.mpr (fun q=>ne (c.unique a.vault.top.lam d xi q)),?_⟩
  · intro eq
    subst y
    exact Bool.false_ne_true ((Heritage.childFree a.vault c _ d).symm.trans yi)
  intro eq
  subst x
  exact Bool.false_ne_true ((Heritage.childFree a.vault d _ c).symm.trans xi)

include on off xz
theorem only : u₀=y := by
  have ⟨jy,ny,lx,nx⟩ := a.distinct c d ne xi yi xy
  have px := a.present c xi jy ny xy
  have py := a.present d yi lx nx (reverseEdge xy)
  have sum := a.heightSum c xi (d.below _ yi) jy xy
  have aux := a.heightSum c xi on off xz
  have eq : H w y=H w u₀ := by grind only
  have nt : y≠tip w k := by
    intro same
    exact py (by rw [same,a.docket.fromTip a.slot];change (_:P)-_=0;grind)
  have nt' : u₀≠tip w k := by
    intro same
    exact py (by rw [eq,same,a.docket.fromTip a.slot];change (_:P)-_=0;grind)
  apply Classical.byContradiction
  intro diff
  have total := a.overlap (a.rawOther c xi (d.below _ yi) jy xy nt)
    (a.rawOther c xi on off xz nt') eq (Ne.symm diff)
  have b := a.beam.total
  have val : H w y-Reopen.Gauge.start w k = -(w.p (tip w k)+w.p (tip w k)) -
      (H w x-Reopen.Gauge.start w k) := by
    rw [←a.docket.fromTip a.slot]
    unfold H height depths at *
    grind only
  rw [val] at total
  let zv := -(w.p (tip w k)+w.p (tip w k))
  let xv := H w x-Reopen.Gauge.start w k
  have same : (zv.aux-xv.aux)+(zv.aux-xv.aux)=zv.aux+zv.aux := total.trans b.symm
  apply px
  change xv.aux=0
  grind only

end Scene
end Slice

#print axioms Slice.Scene.only
end PortChart.Exit
