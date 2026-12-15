import BoardPageBlank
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




variable (kid : ∀l,Child w l k→∀i∈routes l, HasPage u s w l i)
  (all : RealPaths u s w k)
  (leads : ∀l,Child w l k→w.stalk l∈routes k→Lead s w k l)

include a kid all
theorem through {n : Nat}
    (ih : ∀l,Child w l k→w.stalk l∈routes k→∀f, Vector sc u s w k (w.stalk l) f →
      mass ls f<n → Witness u s w k (w.stalk l))
    (mi : y∈routes k) (v : Vector sc u s w k y g) (lt : mass ls g<n) :
    Witness u s w k y := by
  have e := (a.spec _).mp mi
  by_cases below : ∃j,Child w j k ∧ w.sets j y=true
  · obtain ⟨j,c,on⟩ := below
    exact lifted a.base a.slot a.cab a.vault.strict a.stock kid all c (e.2.2.2.2 _ c on)
  rcases physical a.base e.1 with real|disk
  · exact all _ real e.2.1
  obtain ⟨j,mj,slot⟩ := named a.base disk
  have nest := a.docket.below mj a.slot (tipCovers a.base a.cab a.slot mj slot e.2.1)
  have neq : j≠k := by
    rintro rfl
    rcases marks.mp slot with rfl|eq
    · exact Bool.false_ne_true ((a.base.escrow.stalk mj).2.2.symm.trans e.2.1)
    exact e.2.2.1 eq
  obtain ⟨l,c,lo⟩ := canopy a.slot a.docket a.cab mj nest neq
  have off : w.sets l y=false := Bool.eq_false_iff.mpr (fun on=>below ⟨l,c,on⟩)
  rcases marks.mp slot with rfl|rfl
  · by_cases eq : j=l
    · subst l;exact ih _ c mi _ v lt
    have on := (shell a.base a.cab).inside mj c.key eq lo (cabin_iff.mpr (.inr rfl))
    exact False.elim (Bool.false_ne_true (off.symm.trans on))
  exact False.elim (Bool.false_ne_true (off.symm.trans (lo _ (a.docket.both mj).1)))

include leads
theorem recur (n : Nat) :
    ∀j,Child w j k→w.stalk j∈routes k→∀f, Vector sc u s w k (w.stalk j) f →
      mass ls f<n → Witness u s w k (w.stalk j) := by
  induction n with
  | zero => intro j c hit f v lt; omega
  | succ n ih =>
    intro j c adm f v lt
    obtain ⟨x,y,on,off,ne,yes,hit⟩ := leads j c adm
    have out : w.sets k y=true ∧ w.sets j y=false ∧ y≠w.stalk j := ⟨yes,off,ne⟩
    have xp := (kid _ c _ (a.exposedLeft c on out hit)).witness
    apply crossing a.base a.slot a.cab c (a.vault.strict _ c.key) on out hit xp
    by_cases eq : y=tip w k
    · subst y
      exact emptyTip a.base a.slot a.cab c
    have mi := a.right c on out hit eq
    obtain ⟨g,t⟩ := a.vector a.slot mi
    obtain ⟨blank,less⟩ := a.descent c adm on out hit mi v t
    exact a.avoids c kid mi t blank (a.through kid all ih mi t (by omega))

theorem supply : ChildPaths u s w routes k := by
  intro j c adm
  obtain ⟨f,v⟩ := a.vector a.slot adm
  exact a.recur kid all leads _ j c adm f v (Nat.lt_succ_self _)

end Rotor
end Slice

#print axioms Slice.Rotor.supply
end PortChart.Exit
