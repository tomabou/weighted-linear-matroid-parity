import WordAuditSort
namespace WordAudit
set_option maxHeartbeats 2400000
variable {α β:Type} [LE β] [DecidableLE β] [Std.IsLinearOrder β] [DecidableEq β]
    (h:α→β) (t:β)

def matchKey (i:α) := decide (h i=t)

/-- Last value of the left half is the pivot, preserving the earliest
match on equality. At the leaf there is at most one equality test. -/
def seek : Nat→List α→Option α × Nat
  | 0,xs => (xs.find? (matchKey h t),xs.length)
  | d+1,xs =>
    let m:=(xs.length+1)/2
    let l:=xs.take m
    let r:=xs.drop m
    match l.getLast? with
    | none => (none,0)
    | some i =>
      let sub:=seek d (if t≤h i then l else r)
      (sub.1,sub.2+1)

theorem halve {l r:List α} {i:α}
    (ord:(l++r).Pairwise (fun i j=>h i≤h j)) (last:l.getLast?=some i) :
    (if t≤h i then l else r).find? (matchKey h t)=(l++r).find? (matchKey h t) := by
  obtain ⟨a,b,c⟩:=List.pairwise_append.mp ord
  obtain ⟨s,eq⟩:=List.getLast?_eq_some_iff.mp last
  have mi:i∈l:=by simp [eq]
  rw [List.find?_append]
  split
  next low =>
    cases e:l.find? (matchKey h t) with
    | some j => rfl
    | none =>
      have zero:r.find? (matchKey h t)=none:=by
        apply List.find?_eq_none.mpr
        intro j mj test
        have same:h j=t:=of_decide_eq_true test
        have tie:h i=t:=Std.le_antisymm (same ▸ c _ mi _ mj) low
        exact List.find?_eq_none.mp e _ mi (decide_eq_true tie)
      rw [zero]
      rfl
  next high =>
    have zero:l.find? (matchKey h t)=none:=by
      apply List.find?_eq_none.mpr
      intro j mj test
      have same:h j=t:=of_decide_eq_true test
      apply high
      rw [←same]
      rw [eq] at mj a
      rcases List.mem_append.mp mj with mem|mem
      · exact (List.pairwise_append.mp a).2.2 _ mem i List.mem_cons_self
      rw [List.mem_singleton] at mem
      rw [mem]
      exact Std.le_refl _
    rw [zero]
    rfl

theorem sought (d:Nat) (xs:List α) (fit:xs.length≤2^d)
    (ord:xs.Pairwise (fun i j=>h i≤h j)) :
    (seek h t d xs).1=xs.find? (matchKey h t) ∧ (seek h t d xs).2≤d+1 := by
  induction d generalizing xs with
  | zero => exact ⟨rfl,by rw [Nat.pow_zero] at fit;exact fit⟩
  | succ d ih =>
    rw [Nat.pow_succ] at fit
    let m:=(xs.length+1)/2
    let l:=xs.take m
    let r:=xs.drop m
    have eq:l++r=xs:=List.take_append_drop _ _
    have both:(l++r).Pairwise (fun i j=>h i≤h j):=eq.symm ▸ ord
    rw [seek]
    dsimp only
    cases last:l.getLast? with
    | none =>
      have n:=congrArg List.length (List.getLast?_eq_none_iff.mp last)
      unfold l m at n
      rw [List.length_take,List.length_nil] at n
      have zero:xs=[]:=List.length_eq_zero_iff.mp (by omega)
      simp [zero]
    | some i =>
      have size:(if t≤h i then l else r).length≤2^d:=by
        unfold l r m
        split
        · rw [List.length_take];omega
        rw [List.length_drop];omega
      have sorted:(if t≤h i then l else r).Pairwise (fun i j=>h i≤h j):=by
        obtain ⟨left,right,_⟩:=List.pairwise_append.mp both
        split <;> assumption
      obtain ⟨result,cost⟩:=ih _ size sorted
      have finish:=halve h t both last
      rw [eq] at finish
      exact ⟨result.trans finish,Nat.succ_le_succ cost⟩

def search (d:Nat) (xs:List α) :=
  let a:=sort (compareBy h) d xs
  let b:=seek h t d a.1
  (b.1,a.2,b.2)

theorem found (d:Nat) (xs:List α) (fit:xs.length≤2^d) :
    let out:=search h t d xs
    out.2.1≤xs.length*d ∧ out.2.2≤d+1 ∧
    (out.1=none ↔ ∀ i∈xs,h i≠t) ∧
    ∀i,out.1=some i→i∈xs ∧ h i=t := by
  obtain ⟨perm,ord,cost⟩:=orderBy h d xs fit
  obtain ⟨ans,tries⟩:=sought h t d _ (perm.length_eq.symm ▸ fit) ord
  intro out
  refine ⟨cost,tries,?_,?_⟩
  · unfold out search
    dsimp only
    rw [ans,List.find?_eq_none]
    simp only [matchKey,decide_eq_true_eq,perm.mem_iff,ne_eq]
  intro i m
  unfold out search at m
  dsimp only at m
  rw [ans] at m
  have result:=List.find?_some m
  exact ⟨perm.mem_iff.mp (List.mem_of_find?_eq_some m),of_decide_eq_true result⟩

#print axioms found
end WordAudit
