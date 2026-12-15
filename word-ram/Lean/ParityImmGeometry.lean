import ParityImmFrame
import ParityImmApply

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Static support geometry of a new immediate unit. Neither its
off-axis cells nor any zero-price equality are treated as nonzero. -/
namespace ImmGeometry
open Lean.Grind ParityCode ParityGuard ParityGrowthSolve ParityBud
  ParityCollision ImmReady ImmBuild ImmFrame

variable {F P : Type} (u : Input F P)

def pts (g : Nat) := D u :: (ends (lines u)).filter (fun i => decide (i ≠ g))

variable [Field F] [DecidableEq F] [IntModule P] [LE P]
  {t : ParityInit.Table Nat F} {z : Result P} {r g a : Nat}
  (b : Ready u t z r g a)

abbrev f (t : ParityInit.Table Nat F) (z : Result P) (r g a : Nat) :=
  frame u t z g a (t.B++[row u t r])

omit [Field F] [DecidableEq F] [IntModule P] [LE P] in
theorem exposed {i : Nat} (hi : i ∈ ends (lines u)) (ne : i ≠ g) : i ∈ pts u g :=
  List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hi,_root_.decide_eq_true ne⟩)

include b in
theorem same_tip {x : Nat} (mem : x=g ∨ x=a ∨ x=D u) :
    (f u t z r g a).block (T u) = (f u t z r g a).block x := by
  rw [ImmFrame.tip]
  rcases mem with rfl|rfl|rfl
  · exact (ImmFrame.names u _ _ _ _ _ _ b.data.memG).symm
  · exact b.data.together.trans (ImmFrame.names u _ _ _ _ _ _ b.data.memA).symm
  · exact (ImmFrame.bud _ _ _ _ _ _).symm

include b in
theorem oriented {M : Nat → Nat → F} {B N : List Nat}
    (m : ImmMatrix.Data M B N r g a (T u) (D u))
    (off : ∀ i ∈ B, i ∉ N) (orig : (ends (lines u)).Perm (B++N))
    (i j : Nat) (nz : ImmMatrix.L M r g a (T u) (D u) i j ≠ 0) :
    (Outside (f u t z r g a) i j → i ∈ pts u g ∧ j ∈ pts u g) ∧
    ((f u t z r g a).block i = (f u t z r g a).block j →
      (i ∈ ends (lines u) ∧ j ∈ ends (lines u) ∧ i/2=j/2 ∧ M i j ≠ 0) ∨
      (i=T u ∧ j=D u) ∨ (i=T u ∧ (j=g ∨ j=a))) := by
  by_cases tip : i=T u
  · subst i
    have both := (ImmMatrix.tip_iff m).mp nz
    exact ⟨fun out => False.elim (out (same_tip u b both)),fun _ => by grind⟩
  obtain ⟨x,y⟩ := ImmMatrix.support m i j nz
  have ib := (List.mem_cons.mp x).resolve_left tip
  have im := orig.mem_iff.mpr (List.mem_append_left _ ib)
  have ig := ImmApply.distinct _ _ off m.left m.right b.data.together m.ne i ib
  have ng : i ≠ g := by omega
  have nj : j ≠ g := fun eq => nz (eq.symm ▸ ImmMatrix.zero_g m tip)
  have bi : (f u t z r g a).block i = i/2 := ImmFrame.names _ _ _ _ _ _ _ im
  constructor
  · intro _
    refine ⟨exposed u im ng,?_⟩
    rcases List.mem_cons.mp y with eq|jn
    · exact List.mem_cons.mpr (.inl eq)
    · exact exposed u (orig.mem_iff.mpr (List.mem_append_right _ jn)) nj
  · intro same
    rw [bi] at same
    have notD : j ≠ D u := by
      intro eq
      rw [eq,ImmFrame.bud] at same
      exact ig same
    have jm := orig.mem_iff.mpr (List.mem_append_right _ ((List.mem_cons.mp y).resolve_left notD))
    rw [ImmFrame.names u _ _ _ _ _ j jm] at same
    have na : j ≠ a := by have := b.data.together; omega
    rw [ImmMatrix.untouched tip notD nj na] at nz
    exact .inl ⟨im,jm,same,nz⟩

variable [DecidableLE P] (sc : Scalars P) (v : ParityPriceEvent.Valid u sc t)

include b v in
theorem covered (i j : Nat) (nz : table u t r g a i j ≠ 0)
    (out : Outside (f u t z r g a) i j) :
    i ∈ pts u g ∧ j ∈ pts u g := by
  have disj := ImmBuild.dis u sc v
  rcases b.orient with m|m
  · rw [table,if_pos m.row] at nz
    exact (oriented u b m disj v.part i j nz).1 out
  · have rev : ∀ i ∈ t.N, i ∉ t.B := fun i n y => disj i y n
    rw [table,if_neg (rev r m.row),ParityProjection.turn] at nz
    exact ((oriented u b m rev (v.part.trans List.perm_append_comm) j i nz).1
      (Ne.symm out)).symm

include b v in
theorem inside (i j : Nat) (nz : table u t r g a i j ≠ 0)
    (same : (f u t z r g a).block i = (f u t z r g a).block j) :
    (i ∈ ends (lines u) ∧ j ∈ ends (lines u) ∧ i/2=j/2 ∧ t.M i j ≠ 0) ∨
    ((i,j) = (row u t r,col u t r)) ∨
    (i=T u ∧ (j=g ∨ j=a)) ∨ (j=T u ∧ (i=g ∨ i=a)) := by
  have disj := ImmBuild.dis u sc v
  rcases b.orient with m|m
  · rw [table,if_pos m.row] at nz
    rw [ImmBuild.row,ImmBuild.col,if_pos m.row,if_pos m.row]
    rcases (oriented u b m disj v.part i j nz).2 same with q|⟨x,y⟩|h
    · exact .inl q
    · exact .inr (.inl (Prod.ext x y))
    · exact .inr (.inr (.inl h))
  · have rev : ∀ i ∈ t.N, i ∉ t.B := fun i n y => disj i y n
    have neg := rev r m.row
    rw [table,if_neg neg,ParityProjection.turn] at nz
    rw [ImmBuild.row,ImmBuild.col,if_neg neg,if_neg neg]
    rcases (oriented u b m rev (v.part.trans List.perm_append_comm) j i nz).2 same.symm with
      ⟨y,x,e,n⟩|⟨x,y⟩|h
    · exact .inl ⟨x,y,e.symm,n⟩
    · exact .inr (.inl (Prod.ext y x))
    · exact .inr (.inr (.inr h))

include b v in
theorem axes :
    (∀ i ∈ t.B++[row u t r], (f u t z r g a).pos i = true) ∧
    (∀ i ∈ t.N++[col u t r], (f u t z r g a).pos i = false) := by
  have orig := v.part.nodup_iff.mp (ParityPad.nd u)
  have shape := ImmBuild.info u b sc v
  have td : D u ≠ T u := fun eq =>
    (List.nodup_cons.mp shape.nd).1 (List.mem_cons.mpr (.inl eq))
  have all : ((t.B++[row u t r])++(t.N++[col u t r])).Nodup := by
    unfold ImmBuild.row ImmBuild.col
    split
    · exact ImmApply.append orig shape.newT shape.newD td.symm
    · exact ImmApply.append orig shape.newD shape.newT td
  have off := (List.nodup_append.mp all).2.2
  exact ⟨fun _ m => _root_.decide_eq_true m,
    fun i m => _root_.decide_eq_false (fun e => off i e i m rfl)⟩

omit [DecidableEq F] in
include v in
theorem live (r g : Nat) (i : Nat) (m : i ∈ pts u g) :
    i ∈ (t.B++[row u t r])++(t.N++[col u t r]) := by
  rw [pts,List.mem_cons,List.mem_filter] at m
  rcases m with rd|⟨mem,_⟩
  · subst i
    unfold ImmBuild.row ImmBuild.col
    split <;> simp
  · have axis := v.part.mem_iff.mp mem
    simp only [List.mem_append] at axis ⊢
    grind

omit [DecidableLE P] in
include b in
theorem inner (i : Nat) :
    (f u t z r g a).block i = g/2 ↔ i=T u ∨ i=D u ∨ i=g ∨ i=a := by
  change (if i=T u ∨ i=D u then g/2 else i/2) = g/2 ↔ _
  have ne := b.data.ga
  have eq := b.data.together
  split
  · grind
  · rename_i h
    have x : i ≠ T u := fun m => h (.inl m)
    have y : i ≠ D u := fun m => h (.inr m)
    omega

omit [DecidableLE P] in
include b in
theorem visible_inner (i : Nat) (m : i ∈ pts u g) (eq : (f u t z r g a).block i = g/2) :
    i=D u ∨ i=a := by
  rw [pts,List.mem_cons,List.mem_filter,decide_eq_true_eq] at m
  rcases m with rd|⟨mem,ne⟩
  · exact .inl rd
  have nt : i ≠ T u := fun e => fresh u _ (.inl e) mem
  have set := (inner u b i).mp eq
  grind

omit [DecidableLE P] in
include b in
theorem hidden_tip : T u ∉ pts u g := by
  intro mem
  have eq := visible_inner u b (T u) mem (ImmFrame.tip _ _ _ _ _ _)
  have nd := b.nd
  simp at nd
  grind

omit [DecidableLE P] in
include b in
theorem hidden_gate : g ∉ pts u g := by
  have nd := b.nd
  simp [pts] at nd ⊢
  grind

#print axioms exposed
#print axioms same_tip
#print axioms oriented
#print axioms covered
#print axioms inside
#print axioms axes
#print axioms live
#print axioms inner
#print axioms visible_inner
#print axioms hidden_tip
#print axioms hidden_gate
end ImmGeometry
