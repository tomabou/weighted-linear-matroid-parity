import WordTree
namespace WordTree
set_option maxHeartbeats 2000000
set_option maxRecDepth 5700
abbrev Masks := Nat → Nat → Bool
variable {S : Masks} {tip : Nat → Nat} {t l r : Tree} {cs xs ys : List Nat} {i j k : Nat}

def owed (tip : Nat→Nat) (cs xs : List Nat) :=
  (cs.filter fun k=> decide (tip k ∈ xs)).length
def above (S : Masks) (cs : List Nat) (i : Nat) := cs.filter (fun k=>S k i)
def hit (S : Masks) (k : Nat) (xs : List Nat) := ∃i∈xs,S k i=true
def sub (S : Masks) (xs : List Nat) (k : Nat) := xs.filter (S k)
def outside (S : Masks) (xs : List Nat) (k : Nat) := xs.filter (fun i=> !(S k i))

structure Local (S : Masks) (tip : Nat→Nat) (cs xs : List Nat) (t : Tree) : Prop where
  perm : (leaves t).Perm xs
  cost : (names t).length ≤ owed tip cs xs
  prefixOK : ∀ i∈xs,(i,above S cs i)∈chain t
  group : ∀ k∈cs, hit S k xs → ∃ ys, (k,ys)∈families t ∧ ys.Perm (sub S xs k)

theorem plain (S : Masks) (tip : Nat→Nat) (ne : xs≠[]) : ∃ t, Local S tip [] xs t := by
  induction xs with
  | nil => contradiction
  | cons i xs ih =>
    by_cases e : xs=[]
    · subst xs
      exact ⟨.leaf i, .refl _, Nat.le_refl _, by simp [above,chain], by simp⟩
    obtain ⟨t,v⟩ := ih e
    refine ⟨.join (.leaf i) t,?_,?_,?_,by simp⟩
    · exact .cons i v.perm
    · have h := v.cost
      simpa [names,owed] using h
    intro j m
    rcases List.mem_cons.mp m with rfl|mj
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (v.prefixOK _ mj)

theorem paid (tip : Nat→Nat) (S : Masks) (xs cs : List Nat) (k : Nat) :
    owed tip cs (sub S xs k)+owed tip cs (outside S xs k)=owed tip cs xs := by
  unfold owed sub outside
  induction cs with
  | nil => rfl
  | cons i cs ih =>
    by_cases h : tip i∈xs <;> cases test : S k (tip i) <;>
      simp [h,test] at ih ⊢ <;> omega

theorem takeFirst (pos : tip k∈xs) :
    owed tip (k::cs) xs=owed tip cs xs+1 := by
  simp [owed,pos]

theorem union (S : Masks) (xs : List Nat) (k : Nat) :
    (sub S xs k ++ outside S xs k).Perm xs := by
  induction xs with
  | nil => exact .refl _
  | cons i xs ih =>
    cases e : S k i
    · simp only [sub,outside,List.filter_cons,e,Bool.not_false,Bool.false_eq_true,ite_false,ite_true]
      exact (List.perm_middle).trans (.cons i ih)
    simp only [sub,outside,List.filter_cons,e,Bool.not_true,Bool.false_eq_true,ite_false,ite_true]
    exact .cons i ih

def Compatible (S : Masks) (tip : Nat→Nat) (cs : List Nat) (xs : List Nat) :=
  ∀ k∈cs,hit S k xs → tip k∈xs
def Ordered (S : Masks) (cs : List Nat) :=
  cs.Pairwise fun k j=>∀x y,S j x=true→S j y=true→S k x=S k y

theorem filtered (subordinate : ∀ x y,S j x=true→S j y=true→S k x=S k y)
    (e : S j i=true) (f : S k i=true) :
    sub S (sub S xs k) j = sub S xs j := by
  rw [sub,sub,sub,List.filter_filter]
  apply congrArg (fun p => xs.filter p)
  funext a
  cases on : S j a with
  | false => simp
  | true => simp [subordinate a i on e,f]

theorem excluded (subordinate : ∀ x y,S j x=true→S j y=true→S k x=S k y)
    (e : S j i=true) (f : S k i=false) :
    sub S (outside S xs k) j = sub S xs j := by
  rw [sub,outside,sub,List.filter_filter]
  apply congrArg (fun p => xs.filter p)
  funext a
  cases on : S j a with
  | false => simp
  | true => simp [subordinate a i on e,f]
#print axioms paid
end WordTree
