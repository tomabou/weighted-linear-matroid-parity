import WordTreeBranch
namespace WordTree
set_option maxHeartbeats 2000000
set_option maxRecDepth 5700
variable {S : Masks} {tip : Nat → Nat} {t l r : Tree} {cs xs ys : List Nat} {i j k : Nat}

theorem shape (ne : xs≠[]) (ord : Ordered S cs)
    (paid : Compatible S tip cs xs) (m : ∀ k∈cs,S k (tip k)=true) :
    ∃t, Local S tip cs xs t := by
  induction cs generalizing xs with
  | nil => exact plain _ _ ne
  | cons k cs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp ord
    have ok : Coherent S k (k::cs) := by
      intro j mj i l mi ml
      rcases List.mem_cons.mp mj with rfl|mj
      · exact mi.trans ml.symm
      exact head _ mj _ _ mi ml
    have sublist (j : Nat) (mj : j∈cs) : j∈k::cs := List.mem_cons_of_mem _ mj
    have low (j : Nat) (mj : j∈cs) := m _ (sublist j mj)
    apply branch ne ok
    · intro present
      have inL : Compatible S tip cs (sub S xs k) := by
        intro j mj h
        obtain ⟨i,mi,h⟩ := h
        obtain ⟨inxs,first⟩ := List.mem_filter.mp mi
        have test := paid j (sublist j mj) ⟨_,inxs,h⟩
        exact List.mem_filter.mpr ⟨test,(head _ mj _ _ (low j mj) h).trans first⟩
      obtain ⟨t,l⟩ := ih present tail inL low
      obtain ⟨i,mi⟩ := List.exists_mem_of_ne_nil _ present
      obtain ⟨inxs,first⟩ := List.mem_filter.mp mi
      have paidk := paid k List.mem_cons_self ⟨_,inxs,first⟩
      exact ⟨_,wrap l (fun _ p=>(List.mem_filter.mp p).2)
        (List.mem_filter.mpr ⟨paidk,m k List.mem_cons_self⟩)⟩
    intro present
    have inR : Compatible S tip cs (outside S xs k) := by
      intro j mj h
      obtain ⟨i,mi,h⟩ := h
      obtain ⟨inxs,first⟩ := List.mem_filter.mp mi
      have test := paid j (sublist j mj) ⟨_,inxs,h⟩
      exact List.mem_filter.mpr ⟨test,by rw [head _ mj _ _ (low j mj) h];exact first⟩
    obtain ⟨t,r⟩ := ih present tail inR low
    exact ⟨_,skip r (fun _ p=>by simpa using (List.mem_filter.mp p).2)⟩

variable {P : Type} [Lean.Grind.IntModule P]
theorem Local.access (g : Local S tip cs xs t) (p q : Nat→P) :
    (run p q t 0).cost+1 ≤ xs.length+cs.length ∧
    (∀ i∈xs,(i, ((above S cs i).map q).sum) ∈ depths (run p q t 0).out) ∧
    (∀ k∈cs, hit S k xs → ∃ ys : List Nat,ys.Perm (sub S xs k) ∧
      (k,(ys.map p).sum)∈outs (run p q t 0).out) := by
  refine ⟨?_,?_,?_⟩
  · rw [WordTree.cost,g.perm.length_eq]
    exact Nat.add_le_add_left (Nat.le_trans g.cost (List.length_filter_le _ _)) _
  · intro i m
    rw [pre,List.mem_map]
    refine ⟨_,g.prefixOK i m,?_⟩
    change (i,0+_)=_
    exact congrArg (Prod.mk i) (by grind)
  intro k mk h
  obtain ⟨ys,ok,f⟩ := g.group k mk h
  rw [roots]
  exact ⟨ys,f,List.mem_map.mpr ⟨_,ok,rfl⟩⟩

#print axioms shape
#print axioms Local.access
end WordTree
