import ForestDialFrame
import ForestSymmetry

/-!
Verify the incidence, charging and dummy-pair side conditions of the
repository's full Motion interface on this precise contracted state.
-/
namespace ForestLine.Post
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ParityPriceMotion ParityBud ParityGuard ParityClipRay ParityShieldPort
  ParityProgressWitness ParityDefect
open Classical hiding choice
variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z} {x y k : Nat} (q : Post w)
  {R : Nat → Prop} {L : List Nat} {e : Nat × Nat}

theorem interiorReal (m : x/2 ∈ ids u) :
    q.interior x ↔ q.lines (x/2) :=
  ⟨fun h => h.resolve_right (fun d => (fresh m).1 d.2),Or.inl⟩

theorem incidence (k : Nat) (m : x/2 ∈ ids u) :
    q.area k x = true ↔ if k = slot u then q.lines (x/2) else x/2 = k := by
  by_cases h : k = slot u
  · subst k; rw [q.inSlot,ite_eq_left rfl,q.interiorReal m]
  rw [ite_eq_right h,area,cutId,ite_eq_right h,zone,S,decide_eq_true_eq]

theorem constant (k : Nat) (m : e ∈ ParityCollision.lines u) :
    q.area k e.1 = q.area k e.2 := by
  have eq := ParityPriceMotion.real u m
  have a : e.1/2 ∈ ids u := List.mem_range.mpr (ParityPriceDigits.axis u _ <|
    ParityTight.ends_iff.mpr ⟨e,m,.inl rfl⟩)
  apply Bool.eq_iff_iff.mpr
  rw [q.incidence _ a,q.incidence _ (eq ▸ a),eq]

theorem denseSparse (ok : Prepared q) (k : Nat) :
    ((ParityCollision.lines u).filter (fun e => ParityDefect.single t.B e && q.area k e.1)).length ≤ 1 := by
  by_cases h : k = slot u
  · obtain ⟨j,only⟩ : ∃ j, ∀ i, q.lines i → source t.B i = true → i = j := by
      cases ok with
      | source _ _ j _ _ o => exact ⟨j,o⟩
      | normal _ _ _ _ _ _ _ _ n =>
        exact ⟨0,fun i m src => (Bool.false_ne_true ((n i m).symm.trans src)).elim⟩
    apply ParityDefect.subset_bound (B:=[pair j])
      ((ParitySenderReal.nd_lines (ParityPad.nd u)).sublist List.filter_sublist)
    intro e m
    obtain ⟨mem,b⟩ := List.mem_filter.mp m
    obtain ⟨src,inside⟩ := Bool.and_eq_true_iff.mp b
    obtain ⟨p,lt⟩ := circ u mem
    have inc := (q.incidence k (x:=e.1) (List.mem_range.mpr lt)).mp inside
    rw [ite_eq_left h] at inc
    have i := only _ inc (by rw [source,p]; exact src)
    rw [List.mem_singleton,←i,p]
  rw [area,cutId,ite_eq_right h,zone]
  exact sparse u t.B k

theorem normalSource (ok : Prepared q) (m : k ∈ q.ds)
    (he : e ∈ ParityCollision.lines u) (s : ParityDefect.single t.B e = true) : q.area k e.1 = false := by
  obtain ⟨rfl,np⟩ := q.slotDs.mp m
  obtain ⟨p,lt⟩ := circ u he
  apply Bool.eq_false_iff.mpr
  intro h
  have a := (q.interiorReal (List.mem_range.mpr lt)).mp (q.inSlot.mp h)
  cases ok with
  | source pr _ _ _ _ _ => exact np pr
  | normal _ _ _ _ _ _ _ _ n =>
    have f := n _ a
    rw [source,p] at f
    exact Bool.false_ne_true (f.symm.trans s)

theorem separateUs (x : Nat) :
    (q.us.filter (fun k => q.area k x)).length ≤ 1 := by
  let l := q.us.filter (fun k => q.area k x)
  have nd : l.Nodup :=
    (List.nodup_append.mp (List.nodup_append.mp q.noDup).1).2.1.sublist List.filter_sublist
  by_cases h : ∃ j, j ∈ l
  · obtain ⟨j,m⟩ := h
    obtain ⟨mj,aj⟩ := List.mem_filter.mp m
    apply ParityDefect.subset_bound (B:=[j]) nd
    intro k mk
    obtain ⟨mem,ak⟩ := List.mem_filter.mp mk
    exact List.mem_singleton.mpr (q.uniqueMoving (List.mem_append_right _ mem)
      (List.mem_append_right _ mj) ak aj)
  have nil : l = [] := List.eq_nil_iff_forall_not_mem.mpr fun j hj => h ⟨j,hj⟩
  change l.length ≤ 1
  rw [nil]; decide

theorem budOff : ¬ q.covered (bud u) := by
  rintro ((m|⟨_,eq⟩)|m)
  · exact (fresh (q.reached _ m).1).2 rfl
  · unfold bud at eq; omega
  exact (fresh (u:=u) (k:=bud u) (List.mem_filter.mp m).1).2 rfl

theorem crossTip (np : q.parent ≠ none) (m : k ∈ q.cs) :
    q.area k (tip u) ≠ q.area k (bud u) ↔ k = slot u := by
  rcases q.every.mp m with rfl|m
  · have tipOn := q.inSlot (x:=tip u) |>.mpr (.inr ⟨np,rfl⟩)
    have budOff : q.area (slot u) (bud u) = false :=
      Bool.eq_false_iff.mpr (fun h => q.budOff (.inl (q.inSlot.mp h)))
    simp [tipOn,budOff]
  rw [q.oldZone m,S,S,show tip u / 2 = bud u / 2 by unfold bud tip; omega]
  simp [slots _ m]

theorem dummyCross (j : Nat) (hj : j ∈ q.ds) (m : k ∈ q.cs) :
    q.area k (q.pairAt j).1 ≠ q.area k (q.pairAt j).2 ↔ k = j := by
  obtain ⟨rfl,np⟩ := q.slotDs.mp hj
  rw [pairAt,ite_eq_left rfl,pack]
  split
  · exact q.crossTip np m
  exact (ne_comm.trans (q.crossTip np m))

theorem dummyPrice (m : k ∈ q.ds) :
    q.signed (q.pairAt k).1 + q.signed (q.pairAt k).2 = rates u z k := by
  obtain ⟨rfl,np⟩ := q.slotDs.mp m
  obtain ⟨r,pr⟩ := Option.ne_none_iff_exists'.mp np
  rw [pairAt,ite_eq_left rfl,pack,zero]
  split
  · exact (q.dummyDF pr).1
  rw [AddCommMonoid.add_comm]
  exact (q.dummyDF pr).1
#print axioms interiorReal
#print axioms incidence
#print axioms constant
#print axioms denseSparse
#print axioms normalSource
#print axioms separateUs
#print axioms budOff
#print axioms crossTip
#print axioms dummyCross
#print axioms dummyPrice

end ForestLine.Post
