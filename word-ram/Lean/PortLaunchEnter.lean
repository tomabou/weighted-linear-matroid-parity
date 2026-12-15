import PortLaunchDesk

/-! The certified machine boundary supplies all external-state fields.
No old proof, winner metadata, input matching, or invisible interior
oracle is an argument of the decoder. -/
namespace PortLaunch
open Lean.Grind ParityCode ParityPrice ParityGrowth SinglePortStart
  PortController PortPivot PortEvent PortChart ForestLine.Executable
  PortWeighted ParityGuard
open TensorBlocks (Table)

variable {F P : Type} [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Field F] [DecidableEq F]
  [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {D : Job F P} {y : Ctrl F P} {i j : Nat} {t : Table} {price : Cmd}

omit [DecidableEq P] in
theorem partition (D : Job F P) :
    (List.range (span D.u)).Perm ((phase2 D.u D.d).B ++ (phase2 D.u D.d).N) := by
  rw [←fullLabels D.u D.even]
  exact (phase2_valid D.win D.stamped D.even).part

omit [DecidableEq P] in
theorem extent (D : Job F P) (nz : (phase2 D.u D.d).M i j ≠ 0) :
    i < span D.u ∧ j < span D.u := by
  obtain ⟨ib,jn⟩ := (phase2_valid D.win D.stamped D.even).panel i j nz
  exact ⟨List.mem_range.mp ((partition D).mem_iff.mpr (List.mem_append_left _ ib)),
    List.mem_range.mp ((partition D).mem_iff.mpr (List.mem_append_right _ jn))⟩

theorem matrixRead (h : Started t price D y) :
    matrix D.u t y = (phase2 D.u D.d).M := by
  funext i j
  unfold matrix
  dsimp only
  split
  · rename_i g
    rw [h.fresh.base]
    exact h.fresh.data _ g.1 _ g.2
  · rename_i g
    apply Eq.symm
    apply Decidable.byContradiction
    intro nz
    obtain ⟨a,b⟩ := extent D nz
    exact g ⟨Nat.lt_of_lt_of_le a D.dim,Nat.lt_of_lt_of_le b D.dim⟩

theorem shelfRead (h : Started t price D y) :
    (desk D.u D.sc t y).shelf =
      ⟨(phase2 D.u D.d).B,(phase2 D.u D.d).N,[],[],
        (phase2 D.u D.d).M,fun _ _ => 0⟩ := by
  simp only [desk,exactBid h.fresh.signed,matrixRead h]

theorem live (h : Started t price D y) : (desk D.u D.sc t y).LiveState D.sc := by
  have s := h.fresh.signed
  have part := partition D
  have box := (phase2_valid D.win D.stamped D.even).panel
  refine ⟨?_,allRoots s,?_,?_,Book.freeRoots (fun _ _ => rfl),?_,?_,?_⟩
  · rw [shelfRead h]
    simp only [Shelf.Sparse,Shelf.axes,Shelf.Box,Shelf.rows,Shelf.cols,List.append_nil]
    exact ⟨part.nodup_iff.mp List.nodup_range,box⟩
  · intro i r _ eq
    contradiction
  · intro i m
    have hi := visible s (i:=i) (of_decide_eq_true m)
    rw [shelfRead h]
    simp only [Shelf.axes,Shelf.rows,Shelf.cols,List.append_nil]
    exact part.mem_iff.mp (List.mem_range.mpr hi)
  · intro i j _ nz
    rw [shelfRead h] at nz
    obtain ⟨ni,nj⟩ := extent D nz
    obtain ⟨ib,jn⟩ := box i j nz
    change 0 ≤ read D.u y i + read D.u y j
    rw [readExact s ni,readExact s nj]
    exact (resumeDual D.win D.stamped D.even).feasible i j (.inl ⟨ib,jn,nz⟩)
  · intro i h
    exact ⟨i,of_decide_eq_true h,rfl⟩
  · intro i _ idle x sx eq
    change x / 2 = i / 2 at eq
    change (load D.u D.sc y).g.role x = .plus at sx
    change (load D.u D.sc y).g.role i = .idle at idle
    simp only [load,launchFrame,eq] at sx idle
    exact Role.noConfusion (sx.symm.trans idle)

theorem calm (h : Started t price D y) :
    (load D.u D.sc y).Calm (matrix D.u t y) := by
  intro i j l r _ _ m
  rw [roleRead h.fresh.signed] at l r
  rw [matrixRead h] at m
  apply independent_sources D.even D.win D.stamped
    ((source_exact D.even _).mp l) ((source_exact D.even _).mp r)
  have box := (phase2_valid D.win D.stamped D.even).panel
  rcases m with a|a
  · exact .inl ⟨(box _ _ a).1,(box _ _ a).2,a⟩
  · exact .inr ⟨(box _ _ a).1,(box _ _ a).2,a⟩

#print axioms partition
#print axioms extent
#print axioms matrixRead
#print axioms shelfRead
#print axioms live
#print axioms calm

end PortLaunch
