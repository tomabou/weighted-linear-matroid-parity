import FiveScanFast
namespace WordClockTrace
open Lean.Grind

theorem tieSort (rank : Nat → Nat) (le : Nat → Nat → Bool) (test : Nat → Bool)
    (tr : ∀ a b c, le a b → le b c → le a c)
    (total : ∀ a b, le a b || le b a)
    (ls : List Nat) (h : (ls.filter test).Pairwise (fun a b => rank a ≤ rank b)) :
    ((ls.mergeSort le).filter test).Pairwise (fun a b => le b a → rank a≤rank b) := by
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
        exact h.1 b (List.mem_filter.mpr ⟨List.mem_mergeSort.mp z,br.2⟩)
      intro b mb k mk eq
      rcases List.mem_cons.mp mk with e|e
      · subst k
        have u := c b (List.mem_filter.mp mb).1
        simp [eq] at u
      exact t.2.2 b mb k e eq

theorem ranking (l : List Nat) (h : l.Nodup) :
    l.Pairwise (fun a b => l.idxOf a < l.idxOf b) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨off,nd⟩ := List.nodup_cons.mp h
    rw [List.pairwise_cons]
    constructor
    · intro b mb
      have ne : a≠b := fun e=>off (e.symm ▸ mb)
      simp [List.idxOf_cons,ne]
    refine List.Pairwise.imp_of_mem ?_ (ih nd)
    intro x y mx my p
    have nx : a≠x := fun e=>off (e.symm ▸ mx)
    have ny : a≠y := fun e=>off (e.symm ▸ my)
    simp [List.idxOf_cons,nx,ny,p]

theorem filterSort (l : List Nat) (h : l.Nodup) (le : Nat → Nat → Bool)
    (tr : ∀ a b c, le a b → le b c → le a c)
    (total : ∀ a b, le a b || le b a) (f : Nat→Bool) :
    (l.mergeSort le).filter f = (l.filter f).mergeSort le := by
  let xs := l.filter f
  let rank := fun i => xs.idxOf i
  have ord : xs.Pairwise (fun i j => rank i≤rank j) :=
    (ranking xs (h.filter _)).imp fun q => Nat.le_of_lt q
  have tie1 := tieSort rank le f tr total l ord
  have ok (zs : List Nat) : zs.filter (fun _ => true)=zs := List.filter_eq_self.mpr (fun _ _ => rfl)
  have tie2 := tieSort rank le (fun _ => true) tr total xs (by rw [ok];exact ord)
  simp only [ok] at tie2
  have eq := ((List.mergeSort_perm l le).filter f).trans (List.mergeSort_perm xs le).symm
  apply List.Perm.eq_of_pairwise _ (((List.pairwise_mergeSort tr total l).filter f).and tie1)
    ((List.pairwise_mergeSort tr total xs).and tie2) eq
  intro a b ma mb p q
  have h : xs.idxOf a=xs.idxOf b := Nat.le_antisymm (p.2 q.1) (q.2 p.1)
  have aa : a∈xs := List.mem_mergeSort.mp (eq.mem_iff.mp ma)
  have bb : b∈xs := List.mem_mergeSort.mp mb
  have get (i : Nat) (mi : i∈xs) : xs[xs.idxOf i]?=some i := by
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr mi),List.getElem_idxOf]
  have x := get a aa
  rw [h,get b bb] at x
  exact (Option.some.inj x).symm

#print axioms filterSort
end WordClockTrace
