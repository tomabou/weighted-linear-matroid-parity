import PortChartRealWeight

namespace PortChart.Exit
open Lean.Grind ParityBR ParityRank ParityBridge ParityBud ForestLine.Executable ForestSquare
  ParityPeelMixed ParityNonzero ParityInstall ParityConnectSlots ParityPeelPass ParityInsertAug ParityProjection ParityConnectGate
variable {F Q : Type} [Field F] [DecidableEq F] [IntModule Q] [LE Q] [LT Q]
  {b : Proposal F Q} {G : Graph Nat} {m : Nat→Nat} {r i j k : Nat}
  {A I K : Nat→Nat→F} {rs : List Nat}

open ParityCode ParityPrice ParityLayout

/-- Keys are ordered child-last, so that the next augmentation reads
them in reverse and its full repair visits children first. -/
def rack (b : Proposal F Q) : ForestLine.Executable.Shelf F :=
  ⟨b.B',b.N',b.dummyRows.reverse,b.dummyCols.reverse,b.table,b.fit⟩

def roster (b : Proposal F Q) := (b.old++b.new).reverse
def twin (b : Proposal F Q) (k : Nat) := ((b.active k).row,(b.active k).col)
def mask (b : Proposal F Q) (k i : Nat) :=
  if i ∈ (rack b).axes then b.zones k i else false

omit [IntModule Q] [LE Q] [LT Q] in
theorem rackRows (b : Proposal F Q) : (rack b).rows.Perm b.rows :=
  (List.reverse_perm b.dummyRows).append_left _

omit [IntModule Q] [LE Q] [LT Q] in
theorem rackCols (b : Proposal F Q) : (rack b).cols.Perm b.cols :=
  (List.reverse_perm b.dummyCols).append_left _

omit [IntModule Q] [LE Q] [LT Q] in
theorem rackAxes (b : Proposal F Q) : (rack b).axes.Perm (b.rows++b.cols) :=
  (rackRows b).append (rackCols b)

variable (h : Annotated b G)
include h

theorem Annotated.postNd : (b.rows++b.cols).Nodup := by
  have n := ParityConnectLabels.allAfter (ParityConnect.relabel h.labels)
  rw [h.S] at n
  change ((b.B'++b.N')++(b.D++b.E)++(b.U++b.W)++(b.C++b.T)).Nodup at n
  simp only [Proposal.rows,Proposal.cols,List.nodup_append,List.mem_append] at n ⊢
  grind

theorem Annotated.grounded {xs : List Nat} (c : Capital A rs b) (part : xs.Perm (b.B'++b.N')) :
    (rack b).Grounded A rs xs := by
  refine ⟨part,c.basis,ParityInsert.permute c.rep (List.reverse_perm _).symm
    (List.reverse_perm _).symm,(rackAxes b).nodup_iff.mpr h.postNd,?_⟩
  intro i j nz
  have ⟨ri,cj⟩:=c.support i j nz
  exact ⟨(rackRows b).mem_iff.mpr ri,(rackCols b).mem_iff.mpr cj⟩

theorem Annotated.rosterOrder : (roster b).Perm b.cs := (List.reverse_perm _).trans h.all

theorem Annotated.layout : (rack b).Layout ((roster b).map (twin b)) := by
  have left : b.gates.map Gate.row = b.dummyRows := by
    rw [Proposal.gates,List.map_append];exact congrArg (fun xs=>xs++b.T) h.labels.rows
  have right : b.gates.map Gate.col = b.dummyCols := by
    rw [Proposal.gates,List.map_append];exact congrArg (fun xs=>xs++b.C) h.labels.cols
  rw [h.gates] at left right
  simp only [ForestLine.Executable.Shelf.Layout,rack,←left,←right,roster,dr,dc,List.map_reverse,List.map_map]
  exact ⟨rfl,rfl⟩

theorem Annotated.twinIn (m : k∈b.cs) :
    (twin b k).1∈(rack b).axes ∧ (twin b k).2∈(rack b).axes := by
  have ⟨ri,cj⟩ := h.place (h.indexed m).1
  exact ⟨(rackAxes b).mem_iff.mpr (List.mem_append_left _ ri),
    (rackAxes b).mem_iff.mpr (List.mem_append_right _ cj)⟩

#print axioms rackRows
#print axioms rackCols
#print axioms rackAxes
#print axioms Annotated.postNd
#print axioms Annotated.grounded
#print axioms Annotated.rosterOrder
#print axioms Annotated.layout
#print axioms Annotated.twinIn
end PortChart.Exit
