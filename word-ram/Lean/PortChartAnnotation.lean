import ForestCanonical
import PortChartHarvest

namespace PortChart.Exit
open Lean.Grind ParityBR ParityRank ParityBridge ParityBud ForestLine.Executable ForestSquare
  ParityPeelMixed ParityNonzero ParityInstall ParityPeelPass ParityInsertAug ParityProjection ParityConnectGate
variable {F Q : Type} [Field F] [DecidableEq F] [IntModule Q] [LE Q] [LT Q]
  {b : Proposal F Q} {G : Graph Nat} {m : Nat→Nat} {r i j k : Nat}
  {A I K : Nat→Nat→F} {rs : List Nat}

/-- A labelled proposal is independent of the choice of ground matrix.
The persistent cut identifiers need not be in the old-then-new order. -/
structure Annotated (b : Proposal F Q) (G : Graph Nat) where
  d : ParityTight.Dual G (edge b.M b.beforeRows b.beforeCols) Nat Q
  S : d.S=b.zones
  price : d.h=b.a
  q : d.q=b.p
  cs : d.cs=b.cs
  labels : ParityConnect.Board d b.B' b.N' b.H b.R b.Z b.gate b.old b.new
  plan : ParityAugPrice.Plan d b.M b.B b.N b.B' b.N' b.H b.D b.E b.U b.W b.R b.Z
    b.oldGates b.newGates
  only : Only b.M b.X b.Y b.matching
  ids : b.cs.Nodup
  all : (b.old++b.new).Perm b.cs

variable (h : Annotated b G)
include h

theorem Annotated.sized : b.src.Nodup ∧ b.target.Nodup ∧ b.src.length=b.target.length := by
  have l := h.plan.labels
  have eq := (ParityNonzero.regular (ParityAugment.basic l) h.only).1
  refine ⟨l.before,l.after,?_⟩
  have a := l.old.length_eq
  have c := l.new.length_eq
  simp only [List.length_append] at a c eq
  simp only [Proposal.src,Proposal.beforeRows,Proposal.C,Proposal.target,Proposal.rows,
    Proposal.T,List.length_append,List.length_map]
  omega

theorem Annotated.fits :
    b.dummyRows.Nodup ∧ b.dummyCols.Nodup ∧ b.dummyRows.length=b.dummyCols.length := by
  have l := h.plan.labels
  refine ⟨(List.nodup_append.mp (List.nodup_append.mp l.after).1).2.1,
    (List.nodup_append.mp l.alt).2.1,?_⟩
  have r := congrArg List.length h.labels.rows
  have c := congrArg List.length h.labels.cols
  simp only [Proposal.dummyRows,Proposal.dummyCols,Proposal.T,Proposal.C,
    List.length_append,List.length_map] at *
  omega

theorem Annotated.schedule : Schedule b.X b.Y b.matching (b.tags b.matching) b.newGates :=
  ParitySelect.schedule h.plan.labels h.plan.data h.plan.orient h.only.1

theorem Annotated.cards (i : Nat) (hi : i∈b.rows++b.cols) : b.present i := by
  have real : b.B' ++ b.N' ⊆ b.B ++ b.N := h.labels.labels.live.subset
  have old : i ∈ b.B ++ b.N → b.present i := by
    intro m
    left
    simp only [Proposal.beforeRows,Proposal.beforeCols,List.mem_append] at m ⊢
    grind
  simp only [Proposal.rows,Proposal.cols,Proposal.T,Proposal.C,List.mem_append,List.mem_map] at hi
  rcases hi with (x|r|⟨p,m,e⟩)|(n|c|⟨p,m,e⟩)
  · exact old (real (List.mem_append_left _ x))
  · exact .inl (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ r)))
  · exact .inr ⟨p,m,.inl e⟩
  · exact old (real (List.mem_append_right _ n))
  · exact .inl (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ c)))
  exact .inr ⟨p,m,.inr e⟩

theorem Annotated.same (o : Only b.M b.X b.Y m) : ∀ i∈b.X,b.matching i=m i :=
  o.2 _ h.only.1

theorem Annotated.computed (o : Only b.M b.X b.Y m)
    (pd : ∀ S,Product b.src b.target S (b.installed m) I) :
    ∀ i∈b.target,∀ j,b.pivot i j=I i j := by
  obtain ⟨nr,nc,eq⟩ := h.sized
  have p : ∀ S,Product b.src b.target S (b.installed b.matching) I := by
    rw [b.sameInstallation (h.same o) h.schedule]
    exact pd
  exact computedProduct nr nc eq p b.cols

theorem Annotated.table (o : Only b.M b.X b.Y m)
    (pd : ∀ S,Product b.src b.target S (b.installed m) I) : b.table=b.output I := by
  have eq : pad b.rows b.cols b.pivot = pad b.rows b.cols I := by
    funext i j
    rw [pad,pad]
    split
    next e => exact h.computed o pd i (List.mem_append_left _ e.1) j
    rfl
  rw [Proposal.table,Proposal.runEq,eq]
  rfl

theorem Annotated.represent
    (rep : Represents A rs b.B' b.N' b.dummyRows b.dummyCols b.table K) :
    Represents A rs b.B' b.N' b.dummyRows b.dummyCols b.table b.fit := by
  obtain ⟨nr,nc,eq⟩ := h.fits
  have exactFit (i : Nat) (hi : i∈b.dummyCols) (j : Nat) (hj : j∈b.N') : b.fit i j = K i j := by
    apply solutionUnique rep.pivot
      (v:=fun x => gauss b.N' b.dummyRows b.dummyCols b.table b.table x j)
      (w:=fun x => K x j) _ i hi
    intro x hx
    exact (solve b.N' nr nc eq rep.pivot b.table j x hx).trans (rep.solve _ hx j hj).symm
  have same (i : Nat) (j : Nat) (hj : j ∈ b.N') :
      mv b.table b.dummyCols (fun r => b.fit r j) i = mv b.table b.dummyCols (fun r => K r j) i :=
    mv_congr _ _ _ (fun r hr => exactFit r hr j hj)
  refine ⟨rep.pivot,fun i hi j hj => (same i j hj).trans (rep.solve i hi j hj),?_⟩
  intro i hi j hj
  refine Eq.trans ?_ (rep.real _ hi _ hj)
  apply mv_congr
  intro x _
  change sch b.table b.fit b.dummyCols x j = sch b.table K b.dummyCols x j
  rw [sch,sch,same _ _ hj]

#print axioms Annotated.sized
#print axioms Annotated.fits
#print axioms Annotated.schedule
#print axioms Annotated.cards
#print axioms Annotated.same
#print axioms Annotated.computed
#print axioms Annotated.table
#print axioms Annotated.represent
end PortChart.Exit
