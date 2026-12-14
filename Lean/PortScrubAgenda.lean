import PortCueShuffle
import PortRoleJoint

/-! A small scheduling invariant. The suffix of still pending targets
is exact; a job leaves it once, not once per ancestor, and its actual
predecessor must have left first. -/
namespace PortScrub
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortChart.Exit.Sweeper (Cue Plays stage deck card order lane Within)
open PortChart.Exit.Sweeper.Driver (words tag program price)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Desk Frontline)
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z w v : Ctrl F P} {u : Input F P} {t : Table}
  {a b e : Cue} {cs ds es ls rs ps qs : List Cue} {D : Nat→Nat}
  {N T M B A n R i j k l p q : Nat} {f : Frontline F P}
structure DAG (N : Nat) (D : Nat→Nat) (es : List Cue) : Prop where
  room : es.length≤N
  legal : ∀ e∈es,e.Legal N
  uniq : (es.map Cue.target).Nodup
  up : ∀ e∈es,D e.stem<D e.target

structure Agenda (es cs ps : List Cue) : Prop where
  items : (cs++ps).Perm es
  ready : cs.Pairwise (fun a b=>b.target≠a.stem)
  before : ∀ a∈cs,∀ b∈ps,b.target≠a.stem

def Done (ps : List Cue) (i : Nat) := ∀ e∈ps,e.target≠i

theorem Agenda.begin (es : List Cue) : Agenda es [] es :=
  ⟨List.Perm.refl _,List.Pairwise.nil,fun _ g=>False.elim (List.not_mem_nil g)⟩

theorem Agenda.bound (g : DAG N D es) (a : Agenda es cs ps) : cs.length+ps.length≤N := by
  have h := a.items.length_eq
  rw [List.length_append] at h
  exact Nat.le_trans (Nat.le_of_eq h) g.room

theorem Agenda.pending (a : Agenda es cs ps) : ps⊆es :=
  fun _ m=>a.items.subset (List.mem_append.mpr (.inr m))

theorem Agenda.promote (g : DAG N D es) (h : Agenda es cs ps)
    (a : e∈ps) (free : Done ps e.stem) :
    ∃ qs, Agenda es (cs++[e]) qs ∧ Done qs e.target ∧ qs⊆ps ∧
      ∀ b∈ps,b=e ∨ b∈qs := by
  obtain ⟨left,right,eq⟩ := List.mem_iff_append.mp a
  subst ps
  have small : left++right ⊆ left++e::right :=
    (List.Sublist.append_left (List.Sublist.cons e (List.Sublist.refl right)) left).subset
  have perm : (cs++[e]++(left++right)).Perm es := by
    rw [List.append_assoc,List.singleton_append]
    exact (List.perm_middle.symm.append_left cs).trans h.items
  have done : Done (left++right) e.target := by
    have un := (perm.map Cue.target).nodup_iff.mpr g.uniq
    rw [List.map_append,List.map_append,List.map_singleton] at un
    unfold List.Nodup at un
    intro b mb eq
    have ne := (List.pairwise_append.mp un).2.2 _ (List.mem_append.mpr
      (.inr List.mem_cons_self)) _ (List.mem_map.mpr ⟨b,mb,rfl⟩)
    exact ne eq.symm
  refine ⟨left++right,⟨perm,List.pairwise_append.mpr ⟨h.ready,by simp,?_⟩,?_⟩,done,small,?_⟩
  · intro x m b mb
    obtain rfl := List.mem_singleton.mp mb
    exact h.before x m _ a
  · intro x m b mb
    rcases List.mem_append.mp m with l|r
    · exact h.before x l _ (small mb)
    obtain rfl := List.mem_singleton.mp r
    exact free _ (small mb)
  intro b mb
  simp only [List.mem_append,List.mem_cons] at mb ⊢
  exact mb.elim (fun m=>.inr (.inl m)) (fun m=>m.imp_right Or.inr)

def budget (D : Nat→Nat) (es : List Cue) (i : Nat) :=
  (es.filter (fun e=>decide (D e.target≤D i))).length

theorem countMono (le : D i≤D j) (es : List Cue) : budget D es i ≤ budget D es j := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons a es ih =>
    unfold budget at *
    simp only [List.filter_cons,decide_eq_true_eq]
    split <;> split <;> (try simp only [List.length_cons]) <;> omega

theorem cheaper (g : DAG N D es) (m : e∈es) : budget D es e.stem < budget D es e.target := by
  have lt := g.up _ m
  obtain ⟨left,right,eq⟩ := List.mem_iff_append.mp m
  have a := countMono (Nat.le_of_lt lt) left
  have b := countMono (Nat.le_of_lt lt) right
  rw [eq]
  unfold budget at *
  simp only [List.filter_append,List.length_append,List.filter_cons,decide_eq_true_eq,
    ite_eq_left (Nat.le_refl _),ite_eq_right (Nat.not_le_of_lt lt),List.length_cons]
  omega

theorem affordable (g : DAG N D es) : budget D es i≤N :=
  Nat.le_trans (List.length_filter_le _ _) g.room

#print axioms Agenda.begin
#print axioms Agenda.bound
#print axioms Agenda.pending
#print axioms Agenda.promote
#print axioms countMono
#print axioms cheaper
#print axioms affordable

end PortScrub
