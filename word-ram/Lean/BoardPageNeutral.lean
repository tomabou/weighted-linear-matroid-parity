import BoardPageSighted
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

def Neutral (sc : Scalars P) (u : Input F P) (s : Frontline F P) (w : Books P)
    (k j x : Nat) :=
  ∃f,Good (List.range (grand u)) (coeff s.desk.shelf.B) (Ground u w k) f ∧
    (∀i,Ground u w j i→f i=0) ∧
    Enc sc (H w x-Reopen.Gauge.start w k) (ParityRoute.code f (List.range (grand u)))

include a c no stock d xi
theorem forward (yes : w.sets k y=true) (off : w.sets l y=false)
    (other : y≠w.stalk l) (edge : (w.wires s.desk).edge x y) :
    Neutral sc u s w k j x := by
  have diff : l≠j := by
    rintro rfl
    exact no ⟨x,y,xi,off,other,yes,edge⟩
  have visible := (stock _ d.key).2 _ xi
    ⟨y,by simp [cabin,off,show y≠Reopen.bud w l from other],edge.1⟩
  obtain ⟨f,tr,fee⟩ := a.beam.markedAt a.docket a.slot a.even d (stock _ d.key).1 visible
  have s₀ := a.sibling c no d diff
  have use := tr.agree (j:=2*j+1) (by omega)
  exact ⟨f,tr.good a.beam.chart.rule (smallCoeff _) (by intro;contradiction),
    fun i gr=>(use.trans s₀) i (((a.beam.marked j c).2.1 i).mpr gr),fee⟩

omit stock d xi no
theorem chargedAt {f : Nat→Int} (wrd : Wheel.Packed S f)
    (sil : ∀i,¬(Ground u w k i)→f i=0)
    (miss : ∀i,Ground u w j i→f i=0)
    (fee : Enc sc (-(w.p (tip w k)+w.p (tip w k))) (ParityRoute.code f ls)) : False := by
  have eq := a.beam.chart.read wrd a.beam.chart.span sil a.beam.chart.rule.silent
    fee a.beam.total rfl
  obtain ⟨i,slot,e,nz⟩ := a.beam.chart.rule.odd _ (a.beam.marked _ c).1
  exact nz (e.symm.trans ((congrFun eq i).symm.trans (miss i (((a.beam.marked j c).2.1 i).mp slot))))

theorem impossible (vx : Neutral sc u s w k j x) (vy : Neutral sc u s w k j y)
    (sum : H w x+H w y= -(depths w (tip w k)+depths w (tip w k))) :
    False := by
  obtain ⟨f,fx,sx,px⟩ := vx
  obtain ⟨g,gy,sy,py⟩ := vy
  let z := fun i=>f i+g i
  have pack : Wheel.Packed S z := by
    intro i
    have pf : f i=0 ∨ f i=S i := by
      by_cases flag : f i=0
      · exact .inl flag
      exact .inr (fx.used i flag).2.2
    have pg : g i=0 ∨ g i=S i := by
      by_cases flag : g i=0
      · exact .inl flag
      exact .inr (gy.used i flag).2.2
    change f i+g i=0 ∨ f i+g i=S i ∨ f i+g i=S i+S i
    omega
  refine a.chargedAt c pack
    (fun i off=>by simp only [z,fx.zero off,gy.zero off,Int.add_zero])
    (fun i inside=>by simp only [z,sx i inside,sy i inside,Int.add_zero]) ?_
  have bill := ParityPriceRead.add sc px py
  have code : ParityRoute.code z ls = ParityRoute.code f ls+ParityRoute.code g ls :=
    ParityChain.code_add _ _ _ _ (fun _ _=>rfl)
  have pay : -(w.p (tip w k)+w.p (tip w k))=
      (H w x-Reopen.Gauge.start w k)+(H w y-Reopen.Gauge.start w k) := by
    rw [←a.docket.fromTip a.slot]
    unfold H height depths at *
    grind only
  rw [code,pay]
  exact bill

end Zone
end Slice

#print axioms Slice.Zone.impossible
end PortChart.Exit
