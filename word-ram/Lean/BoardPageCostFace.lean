import BoardPageBack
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
def AllUnder (u : Input F P) (w : Books P) (k : Nat) :=
  ∀ x∈ends (graph u),w.sets k x=true→InKid w k x

include a on
theorem bifurcate (cover : AllUnder u w k) : x=tip w k ∨ InKid w k x ∨ IsBud w k x := by
  by_cases buried : InKid w k x
  · exact .inr (.inl buried)
  rcases physical a.base (a.vault.scope k a.slot x on) with actual|disk
  · exact False.elim (buried (cover _ actual on))
  obtain ⟨l,ml,slot⟩ := named a.base disk
  have nest := a.docket.below ml a.slot (tipCovers a.base a.cab a.slot ml slot on)
  by_cases eq : l=k
  · subst l
    rcases marks.mp slot with rfl|q
    · exact False.elim (Bool.false_ne_true ((a.base.escrow.stalk a.slot).2.2.symm.trans on))
    exact .inl q
  obtain ⟨m,d,lo⟩ := canopy a.slot a.docket a.cab ml nest eq
  have outside : w.sets m x=false := Bool.eq_false_iff.mpr (fun inside=>buried ⟨m,d,inside⟩)
  rcases marks.mp slot with rfl|rfl
  · by_cases same : l=m
    · subst m;exact .inr (.inr ⟨l,d,rfl⟩)
    have inside := (shell a.base a.cab).inside ml d.key same lo (cabin_iff.mpr (.inr rfl))
    exact False.elim (Bool.false_ne_true (outside.symm.trans inside))
  exact False.elim (Bool.false_ne_true (outside.symm.trans (lo _ (a.docket.both ml).1)))


theorem choice (cover : AllUnder u w k) : High w k x ∨ IsBud w k x :=
  or_assoc.mpr (a.bifurcate on cover)

theorem strictly (inside : w.sets k y=true) (ext : OpenEdge w k x y)
    (hx : High w k x) (hy : High w k y) :
    toll w k x+toll w k y < sep w.sets (tilt w k) w.cs x y := by
  rw [a.spread ext,on,inside,ite_eq_left rfl]
  have tall {z} (q : High w k z) :
      toll w k z+1=(if InKid w k z then 1 else 0) := by
    rcases q with rfl|h
    · rw [ite_eq_right a.tipZero,toll,ite_eq_left rfl];decide
    rw [ite_eq_left h,a.tollChild h];decide
  have := tall hx
  have := tall hy
  omega

omit on in
theorem deficit (gap : sep w.sets (tilt w k) w.cs x y < toll w k x+toll w k y)
    (cover : AllUnder u w k) :
    (IsBud w k x ∧ (IsBud w k y ∨ w.sets k y=false)) ∨
    (IsBud w k y ∧ (IsBud w k x ∨ w.sets k x=false)) := by
  have outer {r z : Nat} (yes : w.sets k r=true) (miss : w.sets k z=false)
      (h : sep w.sets (tilt w k) w.cs r z < toll w k r+toll w k z) : IsBud w k r := by
    have e : OpenEdge w k r z :=
      fun l d _=>Bool.eq_false_iff.mpr (fun m=>a.noChip miss ⟨l,d,m⟩)
    rw [a.spread e,ite_eq_right (a.noChip miss),yes,miss,ite_eq_right (by decide : true≠false),
      a.tollOff miss] at h
    rcases a.bifurcate yes cover with rfl|q|b
    · rw [ite_eq_right a.tipZero,toll,ite_eq_left rfl] at h;omega
    · rw [ite_eq_left q,a.tollChild q] at h;omega
    exact b
  cases left : w.sets k x <;> cases right : w.sets k y
  · have e : OpenEdge w k x y := fun l d tx=>False.elim (a.noChip left ⟨l,d,tx⟩)
    rw [a.spread e,ite_eq_right (a.noChip left),ite_eq_right (a.noChip right),left,right,ite_eq_left rfl,
      a.tollOff left,a.tollOff right] at gap
    omega
  · rw [ParityTight.sep_symm,Int.add_comm] at gap
    exact .inr ⟨outer right left gap,.inr rfl⟩
  · exact .inl ⟨outer left right gap,.inr rfl⟩
  rcases a.choice left cover with q|q <;> rcases a.choice right cover with r|r
  · by_cases ext : OpenEdge w k x y
    · exact False.elim (Int.lt_asymm gap (a.strictly left right ext q r))
    have both : ∃l,Child w l k ∧ w.sets l x=true ∧ w.sets l y=true := by
      apply Classical.byContradiction
      exact fun n=>ext (fun l d tx=>Bool.eq_false_iff.mpr (fun ty=>n ⟨l,d,tx,ty⟩))
    obtain ⟨l,d,tx,ty⟩ := both
    have X : InKid w k x := ⟨l,d,tx⟩
    have Y : InKid w k y := ⟨l,d,ty⟩
    rw [a.own d tx ty,a.tollChild X,a.tollChild Y] at gap
    omega
  · rw [show sep _ _ _ x y=_ from a.alternating q r] at gap;omega
  · rw [show sep _ _ _ x y=_ from other (a.alternating r q)] at gap;omega
  exact .inl ⟨q,.inl r⟩

end Zone
end Slice

#print axioms Slice.Zone.deficit
end PortChart.Exit
