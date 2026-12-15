import WordClockFilter
import WordAuditSort
namespace WordAudit.Clock
open WordClockTrace

theorem tieMerge (le:Nat→Nat→Bool) (rank:Nat→Nat)
    (tr : ∀ a b c, le a b → le b c → le a c)
    (d : Nat) (xs ys : List Nat) (fit : xs.length+ys.length≤d)
    (s : xs.Pairwise (fun i j => le i j=true))
    (a : xs.Pairwise (fun i j=>le j i → rank i≤rank j))
    (b : ys.Pairwise (fun i j=>le j i → rank i≤rank j))
    (cross : ∀ i∈xs, ∀ j∈ys, rank i≤rank j) :
    (xs.merge ys le).Pairwise (fun i j=>le j i → rank i≤rank j) := by
  induction d generalizing xs ys with
  | zero =>
    have hx : xs=[] := List.length_eq_zero_iff.mp (by omega)
    simpa [hx]
  | succ d ih =>
    cases xs with
    | nil => simpa
    | cons x xs =>
      cases ys with
      | nil => simpa using a
      | cons y ys =>
        simp only [List.length_cons] at fit
        rw [List.merge]
        split
        · rw [List.pairwise_cons]
          refine ⟨?_,ih xs (y::ys) (by rw [List.length_cons];omega)
            (List.pairwise_cons.mp s).2 (List.pairwise_cons.mp a).2 b
            (fun i h=>cross i (List.mem_cons_of_mem _ h))⟩
          intro z mz
          rcases List.mem_append.mp ((List.merge_perm_append le).mem_iff.mp mz) with h|h
          · exact (List.pairwise_cons.mp a).1 z h
          exact fun _=>cross x List.mem_cons_self z h
        next no =>
          rw [List.pairwise_cons]
          refine ⟨?_,ih (x::xs) ys (by rw [List.length_cons];omega)
            s a (List.pairwise_cons.mp b).2
            (fun i h j g=>cross i h j (List.mem_cons_of_mem _ g))⟩
          intro z mz p
          rcases List.mem_append.mp ((List.merge_perm_append le).mem_iff.mp mz) with h|h
          · rcases List.mem_cons.mp h with rfl|h
            · exact False.elim (no p)
            exact False.elim (no (tr x z y ((List.pairwise_cons.mp s).1 z h) p))
          exact (List.pairwise_cons.mp b).1 z h p

theorem tieOrder (le:Nat→Nat→Bool) (rank:Nat→Nat)
    (tr : ∀ a b c, le a b → le b c → le a c) (total:∀ i j,le i j || le j i)
    (d : Nat) (xs : List Nat) (fit : xs.length≤2^d)
    (ord : xs.Pairwise (fun i j=>rank i≤rank j)) :
    (sort le d xs).1.Pairwise (fun i j=>le j i → rank i≤rank j) := by
  induction d generalizing xs with
  | zero => apply List.Pairwise.imp _ ord; intros;assumption
  | succ d ih =>
    rw [Nat.pow_succ] at fit
    let m:=xs.length/2
    have fx:(xs.take m).length≤2^d:=by rw [List.length_take];unfold m;omega
    have fy:(xs.drop m).length≤2^d:=by rw [List.length_drop];unfold m;omega
    have a:=sorted le tr total d _ fx
    have b:=sorted le tr total d _ fy
    let as:=(sort le d (xs.take m)).1
    let bs:=(sort le d (xs.drop m)).1
    have eq:(as++bs).Perm xs:=(a.1.append b.1).trans (List.Perm.of_eq (List.take_append_drop _ _))
    have len:as.length+bs.length≤xs.length:=by rw [←List.length_append,eq.length_eq];exact Nat.le_refl _
    have h:=(List.pairwise_append.mp (show (xs.take m ++ xs.drop m).Pairwise (fun i j=>rank i≤rank j)
      from by rw [List.take_append_drop];exact ord))
    rw [sort]
    dsimp only
    change (merge le xs.length as bs).1.Pairwise _
    rw [(merged le xs.length as bs len).1]
    exact tieMerge le rank tr _ as bs len a.2.1 (ih _ fx h.1) (ih _ fy h.2.1)
      (fun i p j q=>h.2.2 i (a.1.mem_iff.mp p) j (b.1.mem_iff.mp q))

theorem equality (le:Nat→Nat→Bool)
    (tr : ∀ a b c, le a b → le b c → le a c) (total:∀ i j,le i j || le j i)
    (d : Nat) (xs : List Nat) (fit : xs.length≤2^d) (nd:xs.Nodup) :
    (sort le d xs).1=xs.mergeSort le := by
  let rank := fun i => xs.idxOf i
  have ord : xs.Pairwise (fun i j => rank i≤rank j) :=
    (ranking xs nd).imp fun q => Nat.le_of_lt q
  have tie1 := tieOrder le rank tr total d xs fit ord
  have ok (zs : List Nat) : zs.filter (fun _ => true)=zs := List.filter_eq_self.mpr (fun _ _ => rfl)
  have tie2 := tieSort rank le (fun _ => true) tr total xs (by rw [ok];exact ord)
  simp only [ok] at tie2
  have a := sorted le tr total d xs fit
  have eq := a.1.trans (List.mergeSort_perm xs le).symm
  apply List.Perm.eq_of_pairwise _ (a.2.1.and tie1) ((List.pairwise_mergeSort tr total xs).and tie2) eq
  intro a b ma mb p q
  have h : xs.idxOf a=xs.idxOf b := Nat.le_antisymm (p.2 q.1) (q.2 p.1)
  have aa : a∈xs := List.mem_mergeSort.mp (eq.mem_iff.mp ma)
  have bb : b∈xs := List.mem_mergeSort.mp mb
  have get (i : Nat) (mi : i∈xs) : xs[xs.idxOf i]?=some i := by
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr mi),List.getElem_idxOf]
  have x := get a aa
  rw [h,get b bb] at x
  exact (Option.some.inj x).symm

#print axioms equality
end WordAudit.Clock

