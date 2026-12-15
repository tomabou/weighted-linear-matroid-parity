import BoardPageZone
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



open Reopen.Gauge.Spine (depths)
include a c no

/-- Every forward face of every other direct child is blank on this slot. -/
theorem sibling (other : Child w l k) (ne : l≠j) :
    disc.wheel.Agree G U (disc.wheel.side (2*l+1) true) (fun _=>0) := by
  obtain ⟨use,loc,fee⟩ := a.beam.marked _ other
  obtain ⟨d,slot,_⟩ := a.beam.chart.rule.odd _ use
  obtain ⟨m,on⟩ := (loc d).mp slot
  have off : w.sets j (2*d)=false := Bool.eq_false_iff.mpr (fun q=>
    ne (other.unique a.vault.top.lam c on q))
  refine a.silent c no m (other.below _ on) off ?_ (by omega)
  obtain ⟨L,mx,p,z,mat⟩ := a.real l other.key _ m on
  have v := a.page other.key p mx mat m
  apply a.beam.inward a.docket a.slot use fee
    (v.good.weaken (fun i hit=>(loc i).mpr hit))
  have eq : H w (2*d) + w.p (bud w l) + depths w (tip w k) =
      H w (2*d)-Reopen.Gauge.start w l := by
    rw [←a.docket.childDepth a.slot other,Reopen.Gauge.start]
    change _ = _-(-(w.p (bud w l)-ancestorPay w l)-(ancestorPay w l+ancestorPay w l))
    grind only
  rw [eq]
  exact v.fee

include real on
theorem bareSide (bare : ∀l,Child w l k→w.sets l x=false) :
    ∃ b,disc.at u w k x (2*(x/2)) b ∧
      disc.wheel.Agree G U (disc.wheel.side (2*(x/2)) b) (fun _=>0) := by
  have absent : ∀l,Child w l k→cabin w l x=false := by
    intro l key
    apply Bool.eq_false_iff.mpr
    intro yes
    rcases cabin_iff.mp yes with yes|yes
    · exact Bool.false_ne_true ((bare l key).symm.trans yes)
    exact noMark a.base key.key real (marks.mpr (.inl yes))
  have raw : Heritage.Raw s.desk.shelf w (fun _=>[]) k x := by
    refine ⟨a.vault.scope k a.slot x on,on,untippedReal a.base real k a.slot,?_⟩
    intro l p claim
    exact False.elim (Bool.false_ne_true ((bare l p).symm.trans claim))
  obtain ⟨b,face,id⟩ := a.beam.directAt a.vault a.slot a.even a.quiet raw real absent
  exact ⟨b,face,a.silent c no real on (bare j c) id (by omega)⟩

theorem covered : ∃l,Child w l k ∧ w.sets l x=true := by
  apply Classical.byContradiction
  intro none
  have bare : ∀l,Child w l k→w.sets l x=false :=
    fun l p=>Bool.eq_false_iff.mpr (fun yes=>none ⟨l,p,yes⟩)
  obtain ⟨me,_,_⟩ := Page.mateFacts a.even real
  have same (i : Nat) (mi : i∈w.cs) : w.sets i (ForestLine.mate x)=w.sets i x := by
    obtain ⟨e,em,side⟩ := ParityTight.ends_iff.mp real
    obtain ⟨f,g,_⟩ := Page.adjacent a.even em
    have eq := a.vault.real _ mi _ em
    rcases side with rfl|rfl
    · rw [f,eq]
    rw [g,eq]
  obtain ⟨b,left,silent₁⟩ := a.bareSide c no real on bare
  obtain ⟨d,right,silent₂⟩ := a.bareSide c no me ((same _ a.slot).trans on)
    (fun l p=>(same _ p.key).trans (bare _ p))
  have half : ForestLine.mate x/2=x/2 := by unfold ForestLine.mate;omega
  rw [half] at right silent₂
  have truth {v : Nat} {bit : Bool} (entry : disc.at u w k v (2*(x/2)) bit) :
      (if bit then disc.parity (2*(x/2)/2) else !(disc.parity (2*(x/2)/2)))=
      decide (v%2=0) := by
    unfold Disc.at at entry
    rw [ite_eq_left (show 2*(x/2)%2=0 by omega)] at entry
    rcases entry with ⟨l,_,eq,_⟩|⟨_,_,_,eq⟩
    · omega
    exact eq
  have other : d=(!b) := by
    have q := truth left
    have z := truth right
    have e : decide (x%2=0)≠decide (ForestLine.mate x%2=0) := by
      unfold ForestLine.mate
      by_cases ex : x%2=0
      · rw [decide_eq_true ex,decide_eq_false (by omega)];decide
      rw [decide_eq_false ex,decide_eq_true (by omega)];decide
    cases b <;> cases d <;> simp_all only [Bool.false_eq_true,↓reduceIte,
      Bool.not_true,Bool.not_false] <;> grind
  subst d
  have raw : Heritage.Raw s.desk.shelf w (fun _=>[]) k x :=
    ⟨a.vault.scope k a.slot x on,on,untippedReal a.base real k a.slot,
      fun l p claim=>False.elim (Bool.false_ne_true ((bare l p).symm.trans claim))⟩
  have flat := bareData a.vault a.slot a.even raw real (by
    intro l p
    apply Bool.eq_false_iff.mpr
    intro yes
    exact (cabin_iff.mp yes).elim (fun e=>Bool.false_ne_true ((bare l p).symm.trans e))
      (fun eq=>noMark a.base p.key real (marks.mpr (.inl eq))))
  exact a.beam.chart.rule.opposite (a.beam.plain _ flat).1 (a.beam.marked j c).1
    (by omega) b (silent₁.trans silent₂.symm)

end Zone
end Slice

#print axioms Slice.Zone.covered
end PortChart.Exit
