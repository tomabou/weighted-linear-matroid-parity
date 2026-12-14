import PortChartCopyCore

/-! Source projection of arbitrary perfect matchings of the copied
minor.  Cross-fibre traffic would induce a nonempty old row family
without a sink, contradicting the old support uniqueness. -/
namespace PortChart.Copies
open Lean.Grind ParityNonzero ParityCopies ParityAcyclic
set_option maxHeartbeats 1400000
set_option maxRecDepth 4800
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] {M : Nat→Nat→F} {R C T : List Nat}
  {m f g : Nat→Nat} {i j k x y : Nat}
variable {c : ParityCopies.Copies M R C T m} {back : Nat→Nat}
  (d : Labelled c back)
include d

theorem Labelled.oldNd : (R++C).Nodup := by
  obtain ⟨l,r,dis⟩:=List.nodup_append.mp d.nd
  exact List.nodup_append.mpr ⟨(List.nodup_append.mp l).1,(List.nodup_append.mp r).1,
    fun _ a _ b=>dis _ (List.mem_append_left _ a) _ (List.mem_append_left _ b)⟩

theorem Labelled.notR (h : j∈T) : c.row j∉R := fun e=>
  (List.nodup_append.mp (List.nodup_append.mp d.nd).1).2.2 _
    e _ (List.mem_map.mpr ⟨j,h,rfl⟩) rfl

theorem Labelled.notT (h : j∈C) : j∉T := fun e=>
  (List.nodup_append.mp (List.nodup_append.mp d.nd).2.1).2.2 _ h _ e rfl

theorem Labelled.copyR (h : j∈T) : srcR c back (c.row j)=c.src j := by
  rw [srcR,ite_eq_right (d.notR h),d.left _ h]

theorem Labelled.projR (h : i∈rows c) : srcR c back i∈R := by
  rcases List.mem_append.mp h with old|new
  · rw [srcR,ite_eq_left old];exact old
  obtain ⟨j,mj,rfl⟩:=List.mem_map.mp new
  rw [d.copyR mj]
  exact c.start _ mj

omit d in
theorem projC (p : Pair M R C m) (h : j∈C++T) : srcC c j∈R := by
  rw [srcC]
  split
  · exact c.start _ ‹_›
  exact (p.col _ ((List.mem_append.mp h).resolve_right ‹_›)).1

theorem Labelled.shadows (p : Pair M R C m)
    (hi : i∈rows c) (hj : j∈C++T) (nz : M i j≠0) :
    M (srcR c back i) (m (srcC c j))≠0 := by
  rcases List.mem_append.mp hi with old|new
  · rw [srcR,ite_eq_left old]
    rcases List.mem_append.mp hj with left|right
    · rw [srcC,ite_eq_right (d.notT left),(p.col _ left).2]
      exact nz
    rw [srcC,ite_eq_left right]
    intro eq
    rw [c.colCopy _ old _ right,eq] at nz
    simp at nz
  obtain ⟨x,mx,rfl⟩:=List.mem_map.mp new
  rw [d.copyR mx]
  rcases List.mem_append.mp hj with left|right
  · rw [srcC,ite_eq_right (d.notT left),(p.col _ left).2]
    intro eq
    rw [c.rowCopy _ mx _ left,eq] at nz
    simp at nz
  rw [srcC,ite_eq_left right]
  exact inherited c p _ _ mx right nz

theorem Labelled.mass (p : Pair M R C m) :
    ((rows c).map (srcR c back)).Perm ((C++T).map (srcC c)) := by
  rw [rows,List.map_append,List.map_append,List.map_map]
  apply List.Perm.append
  · refine List.Perm.trans ?_ (((paired d.oldNd p).map (srcC c)).symm)
    rw [List.map_map]
    apply List.Perm.of_eq
    apply List.map_congr_left
    intro z mz
    rw [Function.comp_apply,srcR,ite_eq_left mz,srcC,ite_eq_right (d.notT (p.row _ mz).1),
      (p.row _ mz).2.1]
  apply List.Perm.of_eq
  apply List.map_congr_left
  intro z mz
  rw [Function.comp_apply,d.copyR mz,srcC,ite_eq_left mz]

theorem Labelled.closed (p : Pair M R C m)
    (full : Pair M (rows c) (C++T) f)
    (idle : ∀ i∈rows c,srcR c back i=j → srcC c (f i)=j)
    (hi : i∈rows c) (yes : srcC c (f i)=j) : srcR c back i=j := by
  let bit : Nat→Bool := fun x=>decide (x=j)
  have bal := (d.mass p).map bit
  rw [List.map_map,List.map_map] at bal
  have iff := lock d.nd full _ _ bal
    (fun i mi h=>decide_eq_true (idle i mi (_root_.of_decide_eq_true h))) hi
  exact _root_.of_decide_eq_true (iff.mpr (decide_eq_true yes))

theorem Labelled.projected (one : Only M R C m)
    (perm : Pair M (rows c) (C++T) f) (hi : i∈rows c) :
    srcC c (f i)=srcR c back i := by
  classical
  let idle : Nat→Prop := fun z=>∀ x∈rows c,srcR c back x=z → srcC c (f x)=z
  let bad := R.filter (fun z=>decide (¬idle z))
  have put (x : Nat) (mx : x∈R) (a : ¬idle x) : x∈bad :=
    List.mem_filter.mpr ⟨mx,decide_eq_true a⟩
  refine Classical.byContradiction (fun ne=>?_)
  have pos : ∃ z,z∈bad := ⟨_,put _ (d.projR hi) (fun yes=>ne (yes _ hi rfl))⟩
  have nd : bad.Nodup := (List.nodup_append.mp d.oldNd).1.filter _
  obtain ⟨x,hx,sink⟩ := ParityAcyclic.sink d.oldNd one
    (fun _ hx=>(List.mem_filter.mp hx).1) nd pos
  have no : ¬idle x := _root_.of_decide_eq_true (List.mem_filter.mp hx).2
  apply no
  intro y hy eq
  let z := srcC c (f y)
  by_cases ok : idle z
  · have e : srcR c back y=z := d.closed one.1 perm ok hy rfl
    exact e.symm.trans eq
  have mz : z∈bad := put z (projC one.1 (perm.row _ hy).1) ok
  have edge := d.shadows one.1 hy (perm.row _ hy).1 (perm.row _ hy).2.2
  rw [eq] at edge
  exact sink z mz edge

#print axioms Labelled.oldNd
#print axioms Labelled.notR
#print axioms Labelled.notT
#print axioms Labelled.copyR
#print axioms Labelled.projR
#print axioms projC
#print axioms Labelled.shadows
#print axioms Labelled.mass
#print axioms Labelled.closed
#print axioms Labelled.projected
end PortChart.Copies
