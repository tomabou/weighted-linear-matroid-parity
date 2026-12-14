import ForestAxes

/-!
Extend the old cuts without changing any old-axis incidence. Each cut
gets a distinct fresh pair. Both ends of a singleton replacement pair
belong to its strict ancestor iff that ancestor enclosed the singleton.
-/
namespace ForestLine
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ParityBud ParityGuard ForestLine.Executable ParityExplore ParityBridge ParityLayout
  ParityPriceMotion
variable {F P : Type} {u : Input F P} {x y k j : Nat}

def newTip (u : Input F P) (k : Nat) := 2*(slot u+1)+2*k
def newBud (u : Input F P) (k : Nat) := newTip u k+1
def decode (u : Input F P) (x : Nat) := x/2-(slot u+1)

def Executable.Choice.ownerExt (c : Choice) (u : Input F P) (x : Nat) :=
  if x/2 ≤ slot u then c.blockAt u x else c.owner u (decode u x)

def Executable.Choice.zonesExec (c : Choice) (u : Input F P) (k x : Nat) :=
  if x/2 ≤ slot u then c.zone u (Post.cutId u k) x
  else decide (k=decode u x ∧ x%2=0) || (decide (k=slot u) && c.uses (decode u x))

variable [IntModule P] [LE P] [DecidableLE P] [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z} {c : Choice}

namespace Post

variable (q : Post w)
open Classical in
noncomputable def zones (k x : Nat) :=
  if x/2 ≤ slot u then q.area k x
  else decide ((k=decode u x ∧ x%2=0) ∨ (k=slot u ∧ q.lines (decode u x)))

theorem zoneOld (small : x/2 ≤ slot u) : q.zones k x = q.area k x :=
  ite_eq_left small

theorem zoneTip : q.zones k (newTip u j) = true ↔ k=j ∨ k=slot u ∧ q.lines j := by
  have a : ¬ newTip u j/2 ≤ slot u := by unfold newTip; omega
  have b : decode u (newTip u j) = j := by unfold decode newTip; omega
  have d : newTip u j%2=0 := by unfold newTip; omega
  simp [zones,a,b,d]

theorem zoneBud : q.zones k (newBud u j) = true ↔ k=slot u ∧ q.lines j := by
  have a : ¬ newBud u j/2 ≤ slot u := by unfold newBud newTip; omega
  have b : decode u (newBud u j) = j := by unfold decode newBud newTip; omega
  have d : newBud u j%2≠0 := by unfold newBud newTip; omega
  simp [zones,a,b,d]

theorem zoneSingle (m : k ∈ cuts u t) : q.zones k = ParityBare.cut (slot u+1) k := by
  have small : k < slot u := List.mem_range.mp (List.mem_filter.mp m).1
  funext x
  by_cases sm : x/2 ≤ slot u
  · rw [q.zoneOld sm,q.oldZone m]
    simp [ParityBare.cut,S,show x ≠ 2*(slot u+1)+2*k by omega]
  simp only [zones,sm,↓reduceIte,slots _ m,false_and,or_false,
    ParityBare.cut,decide_eq_decide,decode]
  omega

theorem uses (h : Readout c q) : c.uses k = true ↔ q.lines k := by
  rw [Choice.uses,decide_eq_true_eq,h.chosen.lines]
  rfl

theorem zoneRead (h : Readout c q) : c.zonesExec u = q.zones := by
  funext k x
  rw [Choice.zonesExec,h.zone,zones]
  by_cases sm : x/2 ≤ slot u
  · simp [sm,area]
  apply Bool.eq_iff_iff.mpr
  simp [sm,q.uses h]

open Classical in
theorem zoneBlock (h : Readout c q) (m : k ∈ q.cs) (a : q.zones k x = true) :
    c.ownerExt u x = c.owner u k := by
  by_cases sm : x/2 ≤ slot u
  · rw [Choice.ownerExt,ite_eq_left sm]
    rw [q.zoneOld sm] at a
    rcases q.every.mp m with rfl|old
    · rw [groupBlock h (interiorGroup (q.inSlot.mp a)),Choice.owner]
      split <;> rfl
    rw [q.oldZone old] at a
    have eq : x/2 = k := of_decide_eq_true a
    rw [Executable.ownerAt (eq.symm ▸ (List.mem_filter.mp old).1),eq]
  rw [Choice.ownerExt,ite_eq_right sm]
  rw [zones,ite_eq_right sm,decide_eq_true_eq] at a
  rcases a with ⟨e,_⟩|⟨rfl,inside⟩
  · rw [e]
  rw [Choice.owner,ite_eq_left ((q.uses h).mpr inside),Choice.owner]
  split <;> rfl

#print axioms zoneOld
#print axioms zoneTip
#print axioms zoneBud
#print axioms zoneSingle
#print axioms uses
#print axioms zoneRead
#print axioms zoneBlock

end Post

namespace Executive.Packet
variable (a : Packet u sc)

theorem bound (m : x ∈ ParityExplore.axis a.p) : x/2 ≤ slot u := by
  rcases (a.axes x).mp m with h|⟨_,rfl|rfl⟩
  · exact Nat.le_of_lt (List.mem_range.mp h)
  · unfold tip slot; omega
  unfold bud tip slot; omega

theorem agree : RouteDual.Agree a.p a.q.zones :=
  fun _ _ _ hx => a.q.zoneOld (a.bound hx)

theorem old : ∀ x ∈ ParityExplore.axis a.p,
    (select u a.raw.z).ownerExt u x = a.p.g.block x :=
  fun _ hx => ite_eq_left (a.bound hx)

theorem conf : ∀ k ∈ a.p.dual.cs, ∀ i j, a.q.zones k i = true → a.q.zones k j = true →
    (select u a.raw.z).ownerExt u i = (select u a.raw.z).ownerExt u j :=
  fun _ m _ _ i j => (a.q.zoneBlock a.read m i).trans (a.q.zoneBlock a.read m j).symm

#print axioms bound
#print axioms agree
#print axioms old
#print axioms conf

end Executive.Packet
end ForestLine
