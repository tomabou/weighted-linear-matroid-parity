import BoardPageSpread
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



open scoped Classical

def High (w : Books P) (k x : Nat) := x=tip w k ∨ InKid w k x
def Alternates (w : Books P) (k x y : Nat) :=
  (High w k x ∧ IsBud w k y) ∨ (IsBud w k x ∧ High w k y)
def Binding (w : Books P) (k x y : Nat) :=
  sep w.sets (tilt w k) w.cs x y = toll w k x+toll w k y

variable (stock : Stack.Holds sc u s w routes) (inside : w.sets k y=true)
  (hit : (w.wires s.desk).edge x y) (ex : OpenEdge w k x y)

include a
theorem highOn (q : High w k x) : w.sets k x=true := by
  rcases q with rfl|⟨l,d,h⟩
  · exact (a.docket.both a.slot).1
  exact d.below _ h

theorem alternating (q : High w k x) (r : IsBud w k y) : Binding w k x y := by
  have e : OpenEdge w k x y :=
    fun l d _=>Bool.eq_false_iff.mpr (fun h=>a.budZero r ⟨l,d,h⟩)
  unfold Binding
  rw [a.spread e,ite_eq_right (a.budZero r),a.highOn q,a.budOn r,ite_eq_left rfl,a.tollBud r]
  rcases q with rfl|h
  · rw [ite_eq_right a.tipZero,toll,ite_eq_left rfl];decide
  rw [ite_eq_left h,a.tollChild h];decide

omit a in
theorem other (b : Binding w k x y) : Binding w k y x := by
  unfold Binding at *
  rw [ParityTight.sep_symm,Int.add_comm]
  exact b

include c no stock hit ex
theorem highPair (q : High w k x) (r : High w k y) : False := by
  rcases q with rfl|⟨l,d,h⟩ <;> rcases r with rfl|⟨m,e,t⟩
  · exact Reopen.Gauge.noDiag a.vault _ hit.1
  · exact a.noTip c no stock e t (reverseEdge hit)
  · exact a.noTip c no stock d h hit
  have ne : l≠m := by
    rintro rfl
    exact Bool.false_ne_true ((ex _ d h).symm.trans t)
  exact a.noBridge c no stock d e ne h t hit

include on inside
theorem alternates : Alternates w k x y := by
  have side {i : Nat} (m : w.sets k i=true) : High w k i ∨ IsBud w k i :=
    or_assoc.mpr (a.partition c no m)
  rcases side on with q|q <;> rcases side inside with r|r
  · exact False.elim (a.highPair c no stock hit ex q r)
  · exact .inl ⟨q,r⟩
  · exact .inr ⟨q,r⟩
  obtain ⟨l,d,rfl⟩ := q
  obtain ⟨m,e,rfl⟩ := r
  exact False.elim (a.noPair c no d e hit.2)

omit ex in
theorem innerEdge : Binding w k x y := by
  by_cases ext : OpenEdge w k x y
  · rcases a.alternates c no on stock inside hit ext with ⟨u,b⟩|⟨b,u⟩
    · exact a.alternating u b
    exact other (a.alternating u b)
  have both : ∃l,Child w l k ∧ w.sets l x=true ∧ w.sets l y=true := by
    apply Classical.byContradiction
    exact fun n=>ext (fun l d tx=>Bool.eq_false_iff.mpr (fun ty=>n ⟨l,d,tx,ty⟩))
  obtain ⟨l,d,tx,ty⟩ := both
  have X : InKid w k x := ⟨l,d,tx⟩
  have Y : InKid w k y := ⟨l,d,ty⟩
  unfold Binding
  rw [a.own d tx ty,a.tollChild X,a.tollChild Y,Int.add_zero]

omit inside stock hit ex
theorem outerEdge (away : w.sets k y=false) :
    sep w.sets (tilt w k) w.cs x y ≤ toll w k x+toll w k y ∧
      (Binding w k x y ↔ High w k x) := by
  have e : OpenEdge w k x y :=
    fun l d _=>Bool.eq_false_iff.mpr (fun m=>a.noChip away ⟨l,d,m⟩)
  unfold Binding
  rw [a.spread e,ite_eq_right (a.noChip away),on,away,ite_eq_right (by decide : true≠false),a.tollOff away]
  rcases a.partition c no on with rfl|q|b
  · rw [ite_eq_right a.tipZero,toll,ite_eq_left rfl]
    exact ⟨by decide,iff_of_true (by decide) (.inl rfl)⟩
  · rw [ite_eq_left q,a.tollChild q]
    exact ⟨by decide,iff_of_true (by decide) (.inr q)⟩
  rw [ite_eq_right (a.budZero b),a.tollBud b]
  refine ⟨by decide,iff_of_false (by decide) ?_⟩
  rintro (rfl|q)
  · obtain ⟨l,d,eq⟩ := b
    exact Reopen.Gauge.separate a.vault a.slot d.key eq
  exact a.budZero b q

omit on
include stock hit
theorem payable : sep w.sets (tilt w k) w.cs x y ≤ toll w k x+toll w k y := by
  cases left : w.sets k x <;> cases right : w.sets k y
  · have e : OpenEdge w k x y := fun l d tx=>False.elim (a.noChip left ⟨l,d,tx⟩)
    rw [a.spread e,ite_eq_right (a.noChip left),ite_eq_right (a.noChip right),left,right,ite_eq_left rfl,
      a.tollOff left,a.tollOff right]
    decide
  · rw [ParityTight.sep_symm,Int.add_comm]
    exact (a.outerEdge c no right left).1
  · exact (a.outerEdge c no left right).1
  exact Int.le_of_eq (a.innerEdge c no left stock right hit)

#print axioms alternates

end Zone
end Slice

#print axioms Slice.Zone.payable
end PortChart.Exit
