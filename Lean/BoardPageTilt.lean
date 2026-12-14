import BoardPageNoDouble
import PortChartGaugeSignedNames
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



/-- The proof-only integral tangent pays for the side of the missing HH contact.
    No weight-domain division, executable lookup or tie-breaking is used. -/
def IsBud (w : Books P) (k x : Nat) : Prop := ∃l,Child w l k ∧ x=w.stalk l
def InKid (w : Books P) (k x : Nat) : Prop := ∃l,Child w l k ∧ w.sets l x=true

noncomputable def toll (w : Books P) (k x : Nat) : Int := by
  classical
  exact if x=tip w k then -1 else if IsBud w k x then 1 else 0

noncomputable def tilt (w : Books P) (k l : Nat) : Int := by
  classical
  exact if l=k then -1 else if Child w l k then 1 else 0

include a

theorem noChip (miss : w.sets k x=false) : ¬InKid w k x := by
  rintro ⟨l,d,on⟩
  exact Bool.false_ne_true (miss.symm.trans (d.below _ on))

theorem budOn (b : IsBud w k x) : w.sets k x=true := by
  obtain ⟨l,d,rfl⟩ := b
  exact (shell a.base a.cab).inside d.key a.slot d.ne d.below (cabin_iff.mpr (.inr rfl))

theorem budZero (b : IsBud w k x) : ¬InKid w k x := by
  obtain ⟨l,d,rfl⟩ := b
  rintro ⟨m,e,on⟩
  exact Bool.false_ne_true ((Heritage.childFree a.vault d _ e).symm.trans on)

theorem tipZero : ¬InKid w k (tip w k) := by
  rintro ⟨l,d,on⟩
  exact Bool.false_ne_true ((a.safe d).symm.trans on)

theorem tollOff (miss : w.sets k x=false) : toll w k x=0 := by
  have nt : x≠tip w k := by
    rintro rfl
    exact Bool.false_ne_true (miss.symm.trans (a.docket.both a.slot).1)
  have nb : ¬IsBud w k x := fun b=>Bool.false_ne_true (miss.symm.trans (a.budOn b))
  rw [toll,ite_eq_right nt,ite_eq_right nb]

theorem tollChild (q : InKid w k x) : toll w k x=0 := by
  have nt : x≠tip w k := fun e=>a.tipZero (e ▸ q)
  have nb : ¬IsBud w k x := fun b=>a.budZero b q
  rw [toll,ite_eq_right nt,ite_eq_right nb]

theorem tollBud (b : IsBud w k x) : toll w k x=1 := by
  have nt : x≠tip w k := by
    obtain ⟨l,d,rfl⟩ := b
    exact (Reopen.Gauge.separate a.vault a.slot d.key).symm
  rw [toll,ite_eq_right nt,ite_eq_left b]

theorem tollReal (rx : x∈ends (graph u)) : toll w k x=0 := by
  have nt := untippedReal a.base rx _ a.slot
  have nb : ¬IsBud w k x := by
    rintro ⟨l,d,eq⟩
    exact noMark a.base d.key rx (marks.mpr (.inl eq))
  rw [toll,ite_eq_right nt,ite_eq_right nb]

theorem linkToll (ml : l∈w.cs) :
    toll w k (w.link l).1+toll w k (w.link l).2=tilt w k l := by
  classical
  have head : toll w k (tip w l)=(if l=k then -1 else 0) := by
    by_cases eq : l=k
    · subst l;rw [toll,ite_eq_left rfl,ite_eq_left rfl]
    have nt : tip w l≠tip w k := by
      intro same
      have on := (a.docket.both ml).1
      rw [same] at on
      exact Bool.false_ne_true ((a.base.escrow.stalk a.slot).2.2.symm.trans
        (a.docket.below ml a.slot (same.symm ▸ (a.docket.both a.slot).1) _
          (((shell a.base a.cab).shared a.slot ml (Ne.symm eq)).trans on)))
    have nb : ¬IsBud w k (tip w l) := by
      rintro ⟨n,d,yes⟩
      exact Reopen.Gauge.separate a.vault ml d.key yes
    rw [toll,ite_eq_right nt,ite_eq_right nb,ite_eq_right eq]
  have tail : toll w k (bud w l)=(if Child w l k then 1 else 0) := by
    have nt := (Reopen.Gauge.separate a.vault a.slot ml).symm
    have iff : IsBud w k (bud w l)↔Child w l k := by
      constructor
      · rintro ⟨n,d,e⟩
        exact (Names.Mixed.distinct a.base ml d.key e).symm ▸ d
      exact fun d=>⟨l,d,rfl⟩
    rw [toll,ite_eq_right nt]
    simp only [iff]
  have comb : toll w k (tip w l)+toll w k (bud w l)=tilt w k l := by
    rw [head,tail,tilt]
    by_cases eq : l=k
    · have n : ¬Child w l k := fun h=>h.ne eq
      rw [ite_eq_right n,ite_eq_left eq,Int.add_zero]
    rw [ite_eq_right eq,Int.zero_add,ite_eq_right eq]
  unfold tip bud at comb
  split at comb
  · exact comb
  exact (Int.add_comm _ _).trans comb

include c no on
theorem partition : x=tip w k ∨ InKid w k x ∨ IsBud w k x := by
  by_cases buried : InKid w k x
  · exact .inr (.inl buried)
  rcases physical a.base (a.vault.scope k a.slot x on) with actual|disk
  · exact False.elim (buried (a.covered c no actual on))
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

end Zone
end Slice

#print axioms Slice.Zone.partition
end PortChart.Exit
