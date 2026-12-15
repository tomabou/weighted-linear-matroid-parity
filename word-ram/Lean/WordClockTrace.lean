import FiveScanFast

/-! Exact comparison sites on the lazy tournament, including both the
downward test and the repaired node. No charge for unrealized pops. -/
namespace WordClockTrace
open FiveScanTree
set_option maxHeartbeats 1400000
variable {A S : Type} (le : A → A → Bool) (step : S → Option (A × S)) (seq : S → List A)
variable {l r t : Tree A S}

def duel (l r : Tree A S) : List (A × A) :=
  match top l,top r with
  | some x,some y => [(x,y)]
  | _,_ => []

def start : Tree A S → List (A × A)
  | .leaf _ => []
  | .node _ l r => start l ++ start r ++ duel l r

def repair : Tree A S → List (A × A)
  | .leaf _ => []
  | .node _ l r => duel l r ++ if prefer le (top l) (top r) then
      repair l ++ duel (pop le step l).1 r
    else repair r ++ duel l (pop le step r).1

def Valid (P : A → Prop) (xs : List (A × A)) :=
  ∀ v∈xs,P v.1 ∧ P v.2

variable {P : A → Prop} {xs ys : List (A × A)}

theorem Valid.append (l : Valid P xs) (r : Valid P ys) : Valid P (xs++ys) := by
  intro v m
  exact (List.mem_append.mp m).elim (l v) (r v)

theorem head (g : Good le seq t) (cover : ∀ x∈model le seq t,P x)
    {x : A} (v : top t=some x) : P x := by
  rw [front _ _ g] at v
  exact cover x (List.mem_of_mem_head? v)

theorem check (gl : Good le seq l) (gr : Good le seq r)
    (left : ∀ x∈model le seq l,P x) (right : ∀ x∈model le seq r,P x) :
    Valid P (duel l r) := by
  intro z m
  unfold duel at m
  split at m
  next x y a b =>
    rw [List.mem_singleton] at m;subst z
    exact ⟨head le seq gl left a,head le seq gr right b⟩
  all_goals contradiction

theorem one (l r : Tree A S) : (duel l r).length≤1 := by
  unfold duel;split <;> simp

theorem init (g : Good le seq t) (cover : ∀ x∈model le seq t,P x) :
    Valid P (start t) ∧ (start t).length+1≤2^depth t := by
  induction t with
  | leaf => exact ⟨fun _ m=>by contradiction,Nat.le_refl _⟩
  | node _ l r il ir =>
    obtain ⟨gl,gr,_⟩:=g
    simp only [model,List.mem_merge] at cover
    have left := fun x m => cover x (.inl m)
    have right := fun x m => cover x (.inr m)
    obtain ⟨okL,cl⟩ := il gl left
    obtain ⟨okR,cr⟩ := ir gr right
    refine ⟨(okL.append okR).append (check le seq gl gr left right),?_⟩
    have vl := Nat.le_trans cl (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_max_left (depth l) (depth r)))
    have vr := Nat.le_trans cr (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_max_right (depth l) (depth r)))
    rw [start,List.length_append,List.length_append,depth,Nat.pow_succ]
    have := one l r;omega

theorem cost (c : Cursor step seq) (g : Good le seq t) (cover : ∀ x∈model le seq t,P x) :
    Valid P (repair le step t) ∧ (repair le step t).length≤2*(pop le step t).2 := by
  induction t with
  | leaf => exact ⟨fun _ m=>by contradiction,Nat.zero_le _⟩
  | node _ l r il ir =>
    obtain ⟨gl,gr,_⟩:=g
    simp only [model,List.mem_merge] at cover
    have left := fun x m => cover x (.inl m)
    have right := fun x m => cover x (.inr m)
    have cmp := check le seq gl gr left right
    rw [repair,pop]
    split
    · obtain ⟨ok,m⟩ := il gl left
      obtain ⟨h,q,_⟩ := serving le step seq c gl
      refine ⟨cmp.append (ok.append (check le seq h gr ?_ right)),?_⟩
      · rw [q]; exact fun x m => left x (List.mem_of_mem_tail m)
      simp only [List.length_append]
      have := one l r;have := one (pop le step l).1 r;omega
    · obtain ⟨ok,m⟩ := ir gr right
      obtain ⟨h,q,_⟩ := serving le step seq c gr
      refine ⟨cmp.append (ok.append (check le seq gl h left ?_)),?_⟩
      · rw [q]; exact fun x m => right x (List.mem_of_mem_tail m)
      simp only [List.length_append]
      have := one l r;have := one l (pop le step r).1;omega

#print axioms init
#print axioms cost
end WordClockTrace
