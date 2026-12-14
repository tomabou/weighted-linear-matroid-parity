import PortChartRackVault

namespace PortChart.Exit
open Lean.Grind ParityBR ParityRank ParityBridge ParityBud ForestLine.Executable ForestSquare
  ParityPeelMixed ParityNonzero ParityInstall ParityConnectSlots ParityPeelPass ParityInsertAug ParityProjection ParityConnectGate
variable {F Q : Type} [Field F] [DecidableEq F] [IntModule Q] [LE Q] [LT Q]
  {b : Proposal F Q} {G : Graph Nat} {m : Nat→Nat} {r i j k : Nat}
  {A I K : Nat→Nat→F} {rs : List Nat}

open ParityCode ParityPrice ParityLayout

variable {ps : List (Gate Nat)} {a : Tags Nat} {M : Nat→Nat→F}

def Mute (M : Nat→Nat→F) (i : Nat) := ∀ j,M i j=0 ∧ M j i=0

omit [DecidableEq F] in
theorem Mute.writeAll (dead : Mute M i) (off : ∀ p∈ps,i≠p.row ∧ i≠p.col)
    (a : Tags Nat) (m : Nat→Nat) : Mute (build a m M ps) i := by
  induction ps generalizing M with
  | nil => exact dead
  | cons p ps ih =>
    apply ih _ (fun q mq=>off _ (List.mem_cons_of_mem _ mq))
    intro j
    have ⟨l,r⟩ := off p List.mem_cons_self
    simp only [write,ite_eq_right l,ite_eq_right r,(dead _).1,(dead _).2,ite_self,and_self]

omit [DecidableEq F] in
theorem Mute.repaired (dead : Mute M i) (ps : List (Gate Nat)) : Mute (run M ps) i := by
  induction ps generalizing M with
  | nil => exact dead
  | cons p ps ih =>
    apply ih
    intro j
    simp only [fix,ParityInsertFlow.rows,ParityInsertFlow.cols,coeffR,coeffC,
      (dead _).1,(dead _).2,Field.div_eq_mul_inv]
    grind

omit [DecidableEq F] in
theorem Mute.saved {X Y R C : List Nat} (dead : Mute M i)
    (nx : X.Nodup) (ny : Y.Nodup) (len : X.length=Y.length)
    (prod : ∀ S, Product X Y S M I) (inRows : i∈R → i∈X) (inCols : i∈C → i∉X)
    (sub : R⊆Y) (nd : (R++C).Nodup) : Mute (pad R C I) i := by
  have reg := productFree nx ny len (prod X)
  intro j
  constructor
  · rw [pad]
    split
    next q =>
      have xi := inRows q.1
      have yi := sub q.1
      have neq : j≠i := Ne.symm ((List.nodup_append.mp nd).2.2 _ q.1 _ q.2)
      have same := prod [j] i xi j List.mem_cons_self
      have entry : ParityInsertAug.column X M i j=0 := by rw [ParityInsertAug.column,ite_eq_right neq,(dead _).1,ite_self]
      rw [←coord (fun k=>I k j) M yi ny]
      refine Eq.trans ?_ (same.symm.trans entry)
      apply congr_lin
      intro k _
      simp only [ParityInsertAug.column,ite_eq_left yi,(dead _).1]
      by_cases e : k=i
      · subst k; simp only [ite_eq_left xi];grind
      rw [ite_eq_right e,ite_eq_right (Ne.symm e),ite_self]
      grind
    rfl
  rw [pad]
  split
  next q =>
    apply reg (fun x=>I x i) _ j (sub q.1)
    intro x mx
    have same := prod [i] x mx i List.mem_cons_self
    rw [ParityInsertAug.column,ite_eq_right (inCols q.2),(dead _).2] at same
    exact same.symm
  rfl

theorem Annotated.mute (h : Annotated b G) (c : Capital A rs b) (mb : i∈b.B++b.N)
    (dead : Mute b.M i) : Mute b.table i := by
  have absent : i∉b.R++b.Z := by
    rintro mi
    rcases List.mem_append.mp mi with r|z
    · exact (h.only.1.row _ (List.mem_append_left _ r)).2.2 (dead _).1
    obtain ⟨m,eq⟩ := h.only.1.col _ (List.mem_append_left _ z)
    have ne := (h.only.1.row _ m).2.2
    rw [eq] at ne
    exact ne (dead _).2
  have fresh : i∉b.C++b.T := by
    have nd:= (ParityConnect.relabel h.labels).nd
    rw [h.S] at nd
    exact fun t=>(List.nodup_append.mp nd).2.2 _ (List.mem_append_left _ (List.mem_append_left _ mb)) _ t rfl
  have off : ∀ p ∈ b.newGates,i≠p.row ∧ i≠p.col := by
    intro p m
    exact ⟨fun e=>fresh (List.mem_append_right _ (e ▸ List.mem_map_of_mem m)),
      fun e=>fresh (List.mem_append_left _ (e ▸ List.mem_map_of_mem m))⟩
  have stored : Mute (b.installed b.matching) i := dead.writeAll off _ _
  have matchSide : i∈b.B' ↔ i∈b.B := by
    have e:=ParityDefect.toggle h.plan.labels i
    rw [_root_.decide_eq_false absent,Bool.xor_false] at e
    exact of_decide_eq_true (by simp [e])
  have diff : i∉b.D++b.E := by
    exact fun d=>(List.nodup_append.mp (List.nodup_append.mp
      (List.nodup_append.mp h.labels.labels.nd).1).1).2.2 _ mb _ d rfl
  have inside : i∈b.rows → i∈b.src := by
    simp only [Proposal.rows,Proposal.src,Proposal.beforeRows,List.mem_append] at diff fresh ⊢
    grind
  have outside : i∈b.cols → i∉b.src := by
    intro col row
    have nc := (List.nodup_append.mp h.postNd).2.2
    have n := (List.nodup_append.mp (List.nodup_append.mp h.labels.labels.nd).1).2.2
    have om : i∉b.U++b.W := fun e=>n _ (List.mem_append_left _ mb) _ e rfl
    have miss : i∉b.rows := fun m=>nc _ m _ col rfl
    simp only [Proposal.rows,Proposal.src,Proposal.beforeRows,List.mem_append] at om fresh diff row miss
    grind
  rw [Proposal.table,Proposal.runEq]
  exact (stored.saved h.sized.1 h.sized.2.1 h.sized.2.2 c.pivot inside outside
    (List.subset_append_left _ _) h.postNd).repaired _

#print axioms Mute.writeAll
#print axioms Mute.repaired
#print axioms Mute.saved
#print axioms Annotated.mute
end PortChart.Exit
