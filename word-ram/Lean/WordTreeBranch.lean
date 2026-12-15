import WordTreeBuild
namespace WordTree
set_option maxHeartbeats 2000000
set_option maxRecDepth 5700
variable {S : Masks} {tip : Nat → Nat} {t l r : Tree} {cs xs ys : List Nat} {i j k : Nat}

theorem skip (a : Local S tip cs xs t) (no : ∀ i∈xs,S k i=false) :
    Local S tip (k::cs) xs t := by
  refine ⟨a.perm,?_,?_,?_⟩
  · have h := a.cost
    unfold owed at *
    by_cases m : tip k∈xs <;> simp [m] <;> omega
  · intro i mi
    simpa [above,no _ mi] using a.prefixOK i mi
  intro j mj g
  rcases List.mem_cons.mp mj with rfl|mj
  · obtain ⟨i,mi,h⟩ := g
    rw [no _ mi] at h
    contradiction
  exact a.group j mj g

theorem wrap (a : Local S tip cs xs t) (yes : ∀ i∈xs,S k i=true)
    (mem : tip k∈xs) : Local S tip (k::cs) xs (.wrap k t) := by
  refine ⟨a.perm,?_,?_,?_⟩
  · rw [names,List.length_cons,takeFirst mem]
    exact Nat.add_le_add_right a.cost _
  · intro i mi
    rw [chain,List.mem_map]
    exact ⟨_,a.prefixOK i mi,by simp [above,yes _ mi]⟩
  intro j mj g
  rcases List.mem_cons.mp mj with rfl|mj
  · have all : xs.filter (S j)=xs := List.filter_eq_self.mpr yes
    exact ⟨_,List.mem_cons_self,by rw [sub,all];exact a.perm⟩
  obtain ⟨ys,p,e⟩ := a.group j mj g
  exact ⟨ys,List.mem_cons_of_mem _ p,e⟩

def Coherent (S : Masks) (k : Nat) (cs : List Nat) :=
  ∀ j∈cs, ∀ i l, S j i=true→S j l=true→S k i=S k l

theorem merge (a : Local S tip cs (sub S xs k) l)
    (b : Local S tip cs (outside S xs k) r) (ok : Coherent S k cs) :
    Local S tip cs xs (.join l r) := by
  refine ⟨(a.perm.append b.perm).trans (union _ _ _),?_,?_,?_⟩
  · rw [names,List.length_append,←paid tip S xs cs k]
    exact Nat.add_le_add a.cost b.cost
  · intro i mi
    rw [chain,List.mem_append]
    cases on : S k i with
    | true => exact .inl (a.prefixOK i (by simp [sub,on,mi]))
    | false => exact .inr (b.prefixOK i (by simp [outside,on,mi]))
  intro j mj h
  obtain ⟨i,mi,on⟩ := h
  rw [families]
  cases first : S k i with
  | true =>
    obtain ⟨ys,p,e⟩ := a.group j mj ⟨i,by simp [sub,mi,first],on⟩
    rw [filtered (ok j mj) on first] at e
    exact ⟨ys,List.mem_append_left _ p,e⟩
  | false =>
    obtain ⟨ys,p,e⟩ := b.group j mj ⟨i,by simp [outside,mi,first],on⟩
    rw [excluded (ok j mj) on first] at e
    exact ⟨ys,List.mem_append_right _ p,e⟩

theorem branch (ne : xs≠[]) (ok : Coherent S k cs)
    (lhs : sub S xs k≠[] → ∃l, Local S tip cs (sub S xs k) l)
    (rhs : outside S xs k≠[] → ∃r, Local S tip cs (outside S xs k) r) :
    ∃t,Local S tip cs xs t := by
  by_cases s : sub S xs k=[]
  · have all (i : Nat) (mi : i∈xs) : S k i=false := by
      cases f : S k i with
      | false => rfl
      | true =>
        have : i∈sub S xs k := by simp [sub,mi,f]
        rw [s] at this;contradiction
    have out : outside S xs k=xs := List.filter_eq_self.mpr (fun i mi=>by simp [all i mi])
    rw [out] at rhs
    exact rhs ne
  obtain ⟨l,a⟩ := lhs s
  by_cases t : outside S xs k=[]
  · have all (i : Nat) (mi : i∈xs) : S k i=true := by
      cases f : S k i with
      | true => rfl
      | false =>
        have : i∈outside S xs k := by simp [outside,mi,f]
        rw [t] at this;contradiction
    have ins : sub S xs k=xs := List.filter_eq_self.mpr all
    rw [ins] at a
    exact ⟨l,a⟩
  obtain ⟨r,b⟩ := rhs t
  exact ⟨_,merge a b ok⟩

#print axioms branch
end WordTree
