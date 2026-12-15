import ForestSupport
import ForestDispatch
import ParityClipRay

/-!
Natural cut indices for the first post-merge dual motion. All old
singleton source cuts enclosed by the new unit are *held*, not raised.
Thus a wrapped source becoming part of a new source unit is not
charged twice. The physical dummy bud is outside its own cut although
it belongs to the same contracted unit as the tip.
-/
namespace ForestLine.Post
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ParityPriceMotion ParityBud ParityGuard ParityClipRay
open Classical hiding choice
variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z} {r : Axis u t z} {x y k : Nat} (q : Post w)

noncomputable def moving := (cuts u t).filter (fun k => decide (¬q.lines k))
noncomputable def zs := (cuts u t).filter (fun k => !(decide (¬q.lines k)))
noncomputable def us :=
  if q.parent.isSome then q.moving else slot u :: q.moving
noncomputable def cs := q.ds ++ q.us ++ q.zs

def interior (x : Nat) := q.lines (x/2) ∨ (q.parent ≠ none ∧ x = tip u)
def covered (x : Nat) := q.interior x ∨ x/2 ∈ cuts u t

noncomputable def turn (k : Nat) : Role :=
  if k ∈ q.zs then .idle else .minus

theorem movingIff : k ∈ q.moving ↔ k ∈ cuts u t ∧ ¬q.lines k := by
  simp [moving]

theorem stillIff : k ∈ q.zs ↔ k ∈ cuts u t ∧ q.lines k := by
  simp [zs]

theorem slotDs : k ∈ q.ds ↔ k = slot u ∧ q.parent ≠ none := by
  cases h : q.parent <;> simp [ds,h]

theorem sourceUs : k ∈ q.us ↔
    (k = slot u ∧ q.parent = none) ∨ (k ∈ cuts u t ∧ ¬q.lines k) := by
  cases h : q.parent <;> simp [us,h,q.movingIff]

theorem starts : q.ds ++ q.us = slot u :: q.moving := by
  cases h : q.parent <;> simp [ds,us,h]

theorem perm : q.cs.Perm (slot u :: cuts u t) := by
  rw [cs,q.starts,List.cons_append]
  exact (List.filter_append_perm _ _).cons _

theorem every : k ∈ q.cs ↔ k = slot u ∨ k ∈ cuts u t := by
  rw [q.perm.mem_iff,List.mem_cons]

theorem noDup : q.cs.Nodup :=
  q.perm.nodup_iff.mpr (List.nodup_cons.mpr ⟨fun h => slots _ h rfl,nodup u t⟩)

theorem raised (h : k ∈ q.ds ++ q.us) : q.turn k = .minus := by
  have no : k ∉ q.zs := fun m => (List.nodup_append.mp q.noDup).2.2 _ h _ m rfl
  exact ite_eq_right no

theorem oldZone (m : k ∈ cuts u t) : q.area k = S k := by
  rw [area,cutId,ite_eq_right (slots _ m),zone]

theorem inSlot : q.area (slot u) x = true ↔ q.interior x := by
  cases pr : q.parent <;> simp [area,cutId,zone,mask,interior,pr]

theorem byIndex (h : k ∈ q.ds ++ q.us) :
    q.area k x = true ↔
      (k = slot u ∧ q.interior x) ∨ (k ≠ slot u ∧ x/2 = k) := by
  rw [q.starts,List.mem_cons] at h
  rcases h with rfl|m
  · simp [q.inSlot]
  have a := (q.movingIff.mp m).1
  simp [q.oldZone a,slots _ a,S]

theorem coveredIff :
    q.covered x ↔ ∃ k ∈ q.ds ++ q.us, q.area k x = true := by
  constructor
  · rintro (m|m)
    · exact ⟨slot u,by rw [q.starts]; exact List.mem_cons_self,q.inSlot.mpr m⟩
    by_cases h : q.lines (x/2)
    · exact ⟨slot u,by rw [q.starts]; exact List.mem_cons_self,q.inSlot.mpr (.inl h)⟩
    exact ⟨x/2,by rw [q.starts]; exact List.mem_cons_of_mem _ (q.movingIff.mpr ⟨m,h⟩),
      by rw [q.oldZone m]; simp [S]⟩
  rintro ⟨k,h,e⟩
  rcases (q.byIndex h).mp e with ⟨_,m⟩|⟨ne,rfl⟩
  · exact .inl m
  rw [q.starts,List.mem_cons] at h
  exact .inr (q.movingIff.mp (h.resolve_left ne)).1

theorem uniqueMoving {j : Nat}
    (hk : k ∈ q.ds ++ q.us) (hj : j ∈ q.ds ++ q.us)
    (a : q.area k x = true) (b : q.area j x = true) : k = j := by
  have old (m : x/2 ∈ q.moving) (inside : q.interior x) : False := by
    obtain ⟨h,ex⟩ := q.movingIff.mp m
    rcases inside with h'|⟨_,rfl⟩
    · exact ex h'
    exact (fresh (u:=u) (k:=tip u) (List.mem_filter.mp h).1).1 rfl
  rw [q.byIndex hk] at a
  rw [q.byIndex hj] at b
  rw [q.starts,List.mem_cons] at hk hj
  rcases a with ⟨rfl,ak⟩|⟨n,rfl⟩ <;>
    rcases b with ⟨rfl,bj⟩|⟨m,rfl⟩
  · rfl
  · exact (old (hj.resolve_left m) ak).elim
  · exact (old (hk.resolve_left n) bj).elim
  rfl

theorem oneLayer (x : Nat) :
    ParityClipRay.active q.area q.turn q.cs x =
      if q.covered x then [.minus] else [] := by
  have eq : ∀ j ∈ q.cs, q.turn j ≠ .idle ↔ j ∈ q.ds ++ q.us := by
    intro j hj
    constructor
    · intro h
      exact (List.mem_append.mp hj).resolve_right (fun f => h (ite_eq_left f))
    intro m
    rw [q.raised m]; decide
  let l := q.cs.filter (fun k => q.area k x && decide (q.turn k ≠ .idle))
  have mem (j : Nat) : j ∈ l ↔ j ∈ q.ds ++ q.us ∧ q.area j x = true := by
    simp only [l,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨fun e => ⟨(eq _ e.1).mp e.2.2,e.2.1⟩,fun e =>
      ⟨List.mem_append_left _ e.1,e.2,(eq _ (List.mem_append_left _ e.1)).mpr e.1⟩⟩
  change l.map q.turn = _
  split
  next yes =>
    obtain ⟨j,hj,hit⟩ := q.coveredIff.mp yes
    have h : j ∈ l := (mem j).mpr ⟨hj,hit⟩
    have nd : l.Nodup := q.noDup.sublist List.filter_sublist
    have one : l = [j] := by
      have le : l.length ≤ 1 := ParityDefect.subset_bound (B:=[j]) nd
        (fun _ hk => List.mem_singleton.mpr
          (q.uniqueMoving ((mem _).mp hk).1 hj ((mem _).mp hk).2 hit))
      cases e : l with
      | nil => rw [e] at h; contradiction
      | cons a t =>
        rw [e] at h le
        have t0 : t = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_cons] at le; omega)
        subst t
        rw [List.mem_singleton] at h
        rw [h]
    simp [one,q.raised hj]
  next no =>
    have nil : l = [] := List.eq_nil_iff_forall_not_mem.mpr (fun j hj =>
      no (q.coveredIff.mpr ⟨j,((mem _).mp hj)⟩))
    simp [nil]
#print axioms movingIff
#print axioms stillIff
#print axioms slotDs
#print axioms sourceUs
#print axioms starts
#print axioms perm
#print axioms every
#print axioms noDup
#print axioms raised
#print axioms oldZone
#print axioms inSlot
#print axioms byIndex
#print axioms coveredIff
#print axioms uniqueMoving
#print axioms oneLayer

end ForestLine.Post
