import PortRecordFullFrame
import PortScanLift

/-! Equal-height contenders stay in physical label order. This recovers
the *exact* stable array expected by FiveScanFast rather than only an
equally good permutation of it. The whole axis need not be increasing:
only labels of the selected sign and role must be increasing. -/
namespace PortRecordBank
open Lean.Grind ParityCode FiveScan
open FiveScanIndex (Tree items)
open FiveScanFast (axis)
open ParityPrice (Lex)
open PortDeadlineMerge (key)

theorem tieSort (le : Nat → Nat → Bool) (test : Nat → Bool)
    (tr : ∀ a b c, le a b → le b c → le a c)
    (total : ∀ a b, le a b || le b a)
    (ls : List Nat) (h : (ls.filter test).Pairwise (· < ·)) :
    ((ls.mergeSort le).filter test).Pairwise (fun a b => le b a → a≤b) := by
  induction ls with
  | nil => simp
  | cons a ls ih =>
    obtain ⟨l,r,e,d,c⟩ := List.mergeSort_cons tr total a ls
    rw [e,List.filter_append,List.filter_cons]
    rw [List.filter_cons] at h
    cases m : test a with
    | false =>
      rw [m,ite_eq_right (by decide)] at h
      rw [ite_eq_right (by decide),←List.filter_append,←d]
      exact ih h
    | true =>
      rw [m,ite_eq_left rfl,List.pairwise_cons] at h
      have t := ih h.2
      rw [d,List.filter_append,List.pairwise_append] at t
      rw [ite_eq_left rfl,List.pairwise_append,List.pairwise_cons]
      refine ⟨t.1,⟨?_,t.2.1⟩,?_⟩
      · intro b mb _
        have br := List.mem_filter.mp mb
        have z : b ∈ ls.mergeSort le := by rw [d]; exact List.mem_append_right _ br.1
        exact Nat.le_of_lt (h.1 b (List.mem_filter.mpr ⟨List.mem_mergeSort.mp z,br.2⟩))
      intro b mb k mk eq
      rcases List.mem_cons.mp mk with e|e
      · subst k
        have u := c b (List.mem_filter.mp mb).1
        simp [eq] at u
      exact t.2.2 b mb k e eq

variable {F P : Type}

def chosen (z : Task Nat Nat P F) (r s : Bool) (i : Nat) :=
  decide (z.g.pos i=s ∧ (z.g.role i=.plus ∨ z.g.role i=.idle)) &&
    (high z i == r)

def labels (z : Task Nat Nat P F) (r s : Bool) := z.xs.filter (chosen z r s)

variable [LE P] [DecidableLE P]
theorem sortedLabels (z : Task Nat Nat P F) (r s : Bool) :
    axis z r s = (z.xs.mergeSort (heightLe z)).filter (chosen z r s) := by
  rw [axis,group,sortedAxis,List.filter_filter];rfl

theorem permLabels (z : Task Nat Nat P F) (r s : Bool) :
    (axis z r s).Perm (labels z r s) := by
  rw [sortedLabels]
  exact (List.mergeSort_perm _ _).filter _

variable [Std.IsLinearOrder P]
theorem orderedLabels (z : Task Nat Nat P F) (r s : Bool)
    (h : (labels z r s).Pairwise (· < ·)) :
    (axis z r s).Pairwise (fun i j => z.g.h i≤z.g.h j ∧ (z.g.h j≤z.g.h i→i≤j)) := by
  have tr : ∀ a b c, heightLe z a b → heightLe z b c → heightLe z a c := by
    simp only [heightLe,decide_eq_true_eq]; intros; grind
  have total : ∀ a b, heightLe z a b || heightLe z b a := by
    simp only [heightLe,Bool.or_eq_true,decide_eq_true_eq]; intros; grind
  rw [sortedLabels]
  have ord := (List.pairwise_mergeSort tr total z.xs).filter (chosen z r s)
  have ties := tieSort _ (chosen z r s) tr total z.xs h
  exact (ord.and ties).imp fun h => ⟨of_decide_eq_true h.1,fun e => h.2 (decide_eq_true e)⟩

variable {x : Ctrl F P} {n R p : Nat} {f : Nat → Nat} {t : Tree Nat Nat}
theorem Stable.axisEq {z : Task Nat Nat (Lex P) F} {r s : Bool}
    (h : Stable x n R p (labels z r s) f t)
    (inOrder : (labels z r s).Pairwise (· < ·))
    (auth : ∀ i∈labels z r s, key x (point p i)=z.g.h i) :
    items t=axis (PortScanLift.task p z) r s := by
  rw [PortScanLift.axis_eq]
  have perm := permLabels z r s
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ a b =>
    Nat.le_antisymm (a.2 b.1) (b.2 a.1)) (h.ordered.and h.ties) ?_
    (h.perm.trans (perm.symm.map (point p)))
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ (orderedLabels z r s inOrder)
  intro a b ma mb e
  change key x (point p a)≤key x (point p b) ∧
    (key x (point p b)≤key x (point p a) → point p a≤point p b)
  rw [auth a (perm.subset ma),auth b (perm.subset mb)]
  exact ⟨e.1,fun q => Nat.add_le_add_left (Nat.mul_le_mul_left _ (e.2 q)) _⟩

#print axioms tieSort
#print axioms sortedLabels
#print axioms permLabels
#print axioms orderedLabels
#print axioms Stable.axisEq

end PortRecordBank
