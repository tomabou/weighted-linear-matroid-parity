import PeelCode
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Contiguous raw words and local-write frames on the peeling banks. -/
namespace PeelArray
open PeelCode

def Block (a : Nat → Nat) (p : Nat) : List Nat → Prop
  | [] => True
  | i::is => a p=i ∧ Block a (p+1) is

def Outside (a b : Nat → Nat) (p q : Nat) : Prop :=
  ∀ i, i<p ∨ q≤i → b i=a i

def Low (x y : State) (k : Nat) : Prop := ∀ i, i<k → y.r i=x.r i

def Fits (e : Scope) (p n : Nat) : Prop := e.lo≤p ∧ p+n≤e.hi

variable {a b c : Nat → Nat} {x y z : State} {p q k i j : Nat} {L R : List Nat}

theorem Block.copy (h : Block a p L) (m : ∀ i, p≤i → i<p+L.length → b i=a i) :
    Block b p L := by
  induction L generalizing p with
  | nil => exact trivial
  | cons i is ih =>
    rw [List.length_cons] at m
    exact ⟨(m _ (by omega) (by omega)).trans h.1,ih h.2 (fun _ _ _ => m _ (by omega) (by omega))⟩

theorem Block.stable (h : Block a p L) (m : Outside a b i j)
    (apart : p+L.length≤i ∨ j≤p) : Block b p L :=
  h.copy (fun _ _ _ => m _ (by omega))

theorem Block.join (h : Block a p L) (g : Block a (p+L.length) R) : Block a p (L++R) := by
  induction L generalizing p with
  | nil => exact g
  | cons i is ih =>
    rw [List.length_cons,show p+(is.length+1)=p+1+is.length by omega] at g
    exact ⟨h.1,ih h.2 g⟩

theorem Block.split (h : Block a p (L++R)) : Block a p L ∧ Block a (p+L.length) R := by
  induction L generalizing p with
  | nil => exact ⟨trivial,h⟩
  | cons i is ih =>
    obtain ⟨v,w⟩ := ih (p:=p+1) h.2
    rw [List.length_cons,show p+(is.length+1)=p+1+is.length by omega]
    exact ⟨⟨h.1,v⟩,w⟩

theorem Block.cut (h : Block a p (L++i::R)) :
    Block a p L ∧ a (p+L.length)=i ∧ Block a (p+L.length+1) R :=
  ⟨h.split.1,h.split.2.1,h.split.2.2⟩

theorem Outside.refl (a : Nat → Nat) (p q : Nat) : Outside a a p q := fun _ _ => rfl
theorem Outside.one (x : State) (p i : Nat) : Outside x.a (x.store p i).a p (p+1) :=
  fun _ _ => if_neg (by omega)
theorem Outside.trans (h : Outside a b p q) (g : Outside b c q k) (lo : p≤q) (hi : q≤k) :
    Outside a c p k := fun _ _ => (g _ (by omega)).trans (h _ (by omega))
theorem Outside.sub (h : Outside a b p q) (lo : i≤p) (hi : q≤j) :
    Outside a b i j := fun _ _ => h _ (by omega)
theorem Outside.chain (h : Outside a b p q) (g : Outside b c p q) :
    Outside a c p q := fun _ hi => (g _ hi).trans (h _ hi)

theorem Low.refl (x : State) (k : Nat) : Low x x k := fun _ _ => rfl
theorem Low.trans (h : Low x y k) (g : Low y z k) : Low x z k :=
  fun _ hi => (g _ hi).trans (h _ hi)

def bound (N : Nat) (R : List Nat) := ∀ i, i∈R → i<N
theorem bound.tail (h : bound k (i::R)) : bound k R := fun j hj => h j (List.mem_cons_of_mem _ hj)
theorem bound.erase (h : bound k R) (i : Nat) : bound k (R.erase i) :=
  fun j hj => h j (List.mem_of_mem_erase hj)
theorem bound.right (h : bound k (L++R)) : bound k R :=
  fun j hj => h j (List.mem_append.mpr (.inr hj))

#print axioms Block.join
#print axioms Block.split
#print axioms Block.copy
end PeelArray
