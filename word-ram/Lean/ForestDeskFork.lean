import ForestTurnReady
import ForestIndices

/-!
# Recovering roots and cutouts directly from a raw desk

Both arms use the sender roster size as fuel. The operational side
depends only on axis, role, block and predecessor arrays; noncomputable
node witnesses and depth are required only for the correctness proof.
-/
namespace ForestLine.Executable.Desk
open Lean.Grind ParityPrice ParityCode ParityGuard ParityUnits ParitySenderTrack
  ParityGrowthFork
variable {F P : Type} (a : Desk F P) {i j d r : Nat}

def spare : List Nat → Nat
  | [] => 0
  | k::ks => max (k+1) (spare ks)

theorem spareGt {xs : List Nat} (m : i ∈ xs) : i < spare xs := by
  induction xs with
  | nil => contradiction
  | cons k ks ih =>
    rw [spare]
    rcases List.mem_cons.mp m with rfl|u
    · exact Nat.le_max_left _ _
    exact Nat.lt_of_lt_of_le (ih u) (Nat.le_max_right _ _)

def vacant := spare a.shelf.axes

theorem fresh (c : Cutout) : a.shelf.Fresh (a.tag c a.vacant (a.vacant+1)) := by
  change a.vacant ∉ a.shelf.axes ∧ a.vacant+1 ∉ a.shelf.axes ∧ a.vacant ≠ a.vacant+1
  exact ⟨fun m => Nat.lt_irrefl _ (spareGt m),fun m => by
    have lt : a.vacant+1 < a.vacant := spareGt m
    omega,by omega⟩

def trackAt (x : Nat) :=
  climbArray a.s.g.block a.s.prev ((a.domain .plus).length + 1) x []

def ancestorAt (x : Nat) := a.s.g.block (a.trackAt x).1

def indexedFork := ForestLine.Executable.indexedFork a.s.g.block a.s.prev (a.domain .plus)

namespace LiveState
variable [Field F] [IntModule P] [LE P] {a : Desk F P} {sc : Scalars P} (v : a.LiveState sc)
  [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
include v

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem unused : a.s.candidate a.vacant = false :=
  Bool.eq_false_iff.mpr (fun m => Nat.lt_irrefl _ (spareGt (v.bound _ m)))

noncomputable def family (v : a.LiveState sc) : Units a.s.g Nat := v.book.units v.unused

theorem trackRead (m : a.s.g.role i = .plus) : a.trackAt i = track v.family i := by
  obtain ⟨root,route⟩ := generated v.family m
  generalize e : track v.family i = z at root route ⊢
  obtain ⟨x,l⟩ := z
  change Way v.family x l i at route
  change v.family.prev (a.s.g.block x) = none at root
  have sub : (x::l) ⊆ a.domain .plus := by
    intro j h
    have on : a.s.g.role j = .plus := by
      rcases List.mem_cons.mp h with rfl|u
      · exact ParitySenderTrack.start route
      exact pointOn route u
    exact List.mem_filter.mpr ⟨v.live on,decide_eq_true on⟩
  have lim := ParityDefect.subset_bound (steps route) sub
  rw [List.length_cons] at lim
  let n := (a.domain .plus).length + 1
  change climbArray a.s.g.block v.family.prev n i [] = _
  rw [climbed route _ (by unfold n; omega),
      show n-l.length = (n-l.length-1)+1 by unfold n; omega,
      climbArray,root,List.append_nil]

theorem ancestorRead (m : a.s.g.role i = .plus) : a.ancestorAt i = root v.family i := by
  rw [ancestorAt,v.trackRead m]; rfl

variable [DecidableEq F] [DecidableEq P]

theorem forkRead (meet : a.meet = some (i,j)) (same : a.ancestorAt i = a.ancestorAt j) :
    Fork v.family i j (a.indexedFork i j) := by
  obtain ⟨out,mi,mj⟩ := (v.found meet).1
  rw [v.ancestorRead mi,v.ancestorRead mj] at same
  change Fork v.family i j (trim a.s.g.block (a.trackAt i).1 (a.trackAt j).1
    (a.trackAt i).2 (a.trackAt j).2)
  rw [v.trackRead mi,v.trackRead mj]
  exact trimFork (generated v.family mi).2 (generated v.family mj).2 same out

theorem splitRead (meet : a.meet = some (i,j)) (diff : a.ancestorAt i ≠ a.ancestorAt j) :
    root v.family i ≠ root v.family j := by
  obtain ⟨_,mi,mj⟩ := (v.found meet).1
  rwa [v.ancestorRead mi,v.ancestorRead mj] at diff

theorem clippedRead (meet : a.meet = some (i,j)) (same : a.ancestorAt i = a.ancestorAt j)
    (fresh : a.shelf.Fresh (a.tag (a.indexedFork i j) r d)) :
    let b := a.clip (a.indexedFork i j) r d
    b.LiveState sc ∧ b.meet = none ∧ b.quota < a.quota := by
  have f := v.forkRead meet same
  obtain ⟨w,z⟩ := v.clipped (u:=v.family) rfl rfl f meet fresh
  exact ⟨w,z,v.clipDrop (u:=v.family) rfl rfl f meet fresh⟩

#print axioms spareGt
#print axioms fresh
#print axioms unused
#print axioms trackRead
#print axioms ancestorRead
#print axioms forkRead
#print axioms splitRead
#print axioms clippedRead
end LiveState
end ForestLine.Executable.Desk
