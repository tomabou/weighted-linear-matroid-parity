import WordAuditSeek
namespace WordAudit
set_option maxHeartbeats 2400000
variable {α β:Type} [LE β] [DecidableLE β] [Std.IsLinearOrder β] [DecidableEq β]
    (h:α→β) (t:β)

theorem stableMerge (xs ys:List α)
    (ord:xs.Pairwise (fun i j=>h i≤h j)) :
    (xs.merge ys (compareBy h)).find? (matchKey h t)=(xs++ys).find? (matchKey h t) := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    induction ys with
    | nil => simp
    | cons y ys jh =>
      rw [List.merge]
      split
      · rw [List.cons_append,List.find?_cons,List.find?_cons,ih _ (List.pairwise_cons.mp ord).2]
      next gt =>
        rw [List.find?_cons]
        split
        next hit =>
          have eq:h y=t:=of_decide_eq_true hit
          have none:(x::xs).find? (matchKey h t)=none:=by
            apply List.find?_eq_none.mpr
            intro i m test
            have tie:h i=t:=of_decide_eq_true test
            apply gt
            apply decide_eq_true
            have low:h x≤h i:=by
              rcases List.mem_cons.mp m with rfl|mem
              · exact Std.le_refl _
              exact (List.pairwise_cons.mp ord).1 _ mem
            rw [eq,←tie]
            exact low
          rw [List.find?_append,none,List.find?_cons,hit];rfl
        next miss =>
          simp only [jh,List.find?_append,List.find?_cons,miss]

theorem stableSort (d:Nat) (xs:List α) (fit:xs.length≤2^d) :
    (sort (compareBy h) d xs).1.find? (matchKey h t)=xs.find? (matchKey h t) := by
  induction d generalizing xs with
  | zero => rfl
  | succ d ih =>
    rw [Nat.pow_succ] at fit
    let m:=xs.length/2
    have u:(xs.take m).length≤2^d:=by rw [List.length_take];unfold m;omega
    have v:(xs.drop m).length≤2^d:=by rw [List.length_drop];unfold m;omega
    obtain ⟨p,ord,_⟩:=orderBy h d _ u
    have perm:=(orderBy h d _ v).1
    let as:=(sort (compareBy h) d (xs.take m)).1
    let bs:=(sort (compareBy h) d (xs.drop m)).1
    have eq:(as++bs).Perm xs:=(p.append perm).trans (List.Perm.of_eq (List.take_append_drop _ _))
    have ne:=merged (compareBy h) xs.length as bs
      (by rw [←List.length_append,eq.length_eq];exact Nat.le_refl _)
    rw [sort]
    change (merge (compareBy h) xs.length as bs).1.find? _ = _
    rw [ne.1,stableMerge h t _ _ ord,List.find?_append]
    rw [ih _ u,ih _ v,←List.find?_append,List.take_append_drop]

theorem stable (d:Nat) (xs:List α) (fit:xs.length≤2^d) :
    let out:=search h t d xs
    out.1=xs.find? (matchKey h t) ∧ out.2.1≤xs.length*d ∧ out.2.2≤d+1 := by
  obtain ⟨perm,ord,cost⟩:=orderBy h d xs fit
  obtain ⟨ans,tries⟩:=sought h t d _ (perm.length_eq.symm ▸ fit) ord
  exact ⟨ans.trans (stableSort h t d xs fit),cost,tries⟩

#print axioms stable
end WordAudit
