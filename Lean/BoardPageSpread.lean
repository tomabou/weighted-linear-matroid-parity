import BoardPageTilt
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
noncomputable def coveredIn (w : Books P) (k x : Nat) (L : List Nat) : Int := by
  classical
  exact if ∃l∈L,Child w l k ∧ w.sets l x=true then 1 else 0

include a
theorem first (absent : l∉L) :
    coveredIn w k x (l::L)=(if (Child w l k ∧ w.sets l x=true : Prop)
      then 1 else (0:Int)) + coveredIn w k x L := by
  classical
  by_cases haveIt : Child w l k ∧ w.sets l x=true
  · have elsewhere : ¬ ∃n∈L,Child w n k ∧ w.sets n x=true := by
      rintro ⟨n,mn,d,hi⟩
      exact absent ((haveIt.1.unique a.vault.top.lam d haveIt.2 hi).symm ▸ mn)
    rw [coveredIn,coveredIn,ite_eq_left (show ∃n∈l::L,Child w n k ∧ w.sets n x=true from
      ⟨l,List.mem_cons_self,haveIt⟩),ite_eq_right elsewhere,ite_eq_left haveIt,Int.add_zero]
  have iff : (∃n∈l::L,Child w n k ∧ w.sets n x=true) ↔
      ∃n∈L,Child w n k ∧ w.sets n x=true := by
    constructor
    · rintro ⟨n,mn,d,hi⟩
      exact ⟨n,(List.mem_cons.mp mn).resolve_left (fun e=>haveIt (e ▸ And.intro d hi)),d,hi⟩
    rintro ⟨n,mn,z⟩
    exact ⟨n,List.mem_cons_of_mem _ mn,z⟩
  rw [coveredIn,coveredIn,ite_eq_right haveIt,Int.zero_add]
  simp only [iff]

theorem distributed (e : OpenEdge w k x y) (nd : L.Nodup) :
    sep w.sets (tilt w k) L x y =
      coveredIn w k x L + coveredIn w k y L -
        (if k∈L ∧ w.sets k x≠w.sets k y then 1 else 0) := by
  classical
  induction L with
  | nil => simp [sep,coveredIn]
  | cons l L ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
    rw [sep,ih tail,a.first (x:=x) absent,a.first (x:=y) absent,tilt]
    by_cases same : l=k
    · subst l
      have nc : ¬ Child w k k := fun d=>d.ne rfl
      simp only [nc,false_and,↓reduceIte,List.mem_cons_self,absent,true_and]
      by_cases eq : w.sets k x=w.sets k y
      · rw [ite_eq_left eq,ite_eq_right (fun ne=>ne eq)];omega
      rw [ite_eq_right eq,ite_eq_left eq];omega
    simp only [ite_eq_right same,List.mem_cons,Ne.symm same,false_or]
    by_cases child : Child w l k
    · simp only [child,true_and]
      cases xx : w.sets l x <;> cases yy : w.sets l y <;>
        simp only [Bool.true_eq_false,Bool.false_eq_true,↓reduceIte] <;> try omega
      exact False.elim (Bool.false_ne_true ((e l child xx).symm.trans yy))
    simp only [child,false_and,↓reduceIte,ite_self]
    omega

theorem spread (e : OpenEdge w k x y) :
    sep w.sets (tilt w k) w.cs x y =
      (if (InKid w k x : Prop) then 1 else 0)+
      (if (InKid w k y : Prop) then 1 else 0)-
      (if w.sets k x=w.sets k y then 0 else 1) := by
  classical
  have q (i : Nat) : (∃l∈w.cs,Child w l k ∧ w.sets l i=true)↔InKid w k i :=
    ⟨fun ⟨l,_,d,on⟩=>⟨l,d,on⟩,fun ⟨l,d,on⟩=>⟨l,d.key,d,on⟩⟩
  rw [a.distributed e a.vault.unique,coveredIn,coveredIn]
  simp only [q,a.slot,true_and]
  by_cases eq : w.sets k x=w.sets k y
  · rw [ite_eq_right (show ¬(w.sets k x≠w.sets k y) from fun ne=>ne eq),ite_eq_left eq]
  rw [ite_eq_left eq,ite_eq_right eq]

theorem own (d : Child w l k) (in₁ : w.sets l x=true) (in₂ : w.sets l y=true) :
    sep w.sets (tilt w k) w.cs x y=0 := by
  classical
  suffices ∀ L, sep w.sets (tilt w k) L x y=0 from this _
  intro L
  induction L with
  | nil => rfl
  | cons m L ih =>
    rw [sep,ih,Int.add_zero,tilt]
    by_cases same : m=k
    · subst m;rw [ite_eq_left ((d.below _ in₁).trans (d.below _ in₂).symm)]
    by_cases sameKid : m=l
    · subst m;rw [ite_eq_left (in₁.trans in₂.symm)]
    by_cases child : Child w m k
    · have tx : w.sets m x=false :=
        Bool.eq_false_iff.mpr (fun on=>sameKid (child.unique a.vault.top.lam d on in₁))
      have ty : w.sets m y=false :=
        Bool.eq_false_iff.mpr (fun on=>sameKid (child.unique a.vault.top.lam d on in₂))
      rw [tx,ty,ite_eq_left rfl]
    simp only [ite_eq_right same,ite_eq_right child,ite_self]

end Zone
end Slice

#print axioms Slice.Zone.own
end PortChart.Exit
