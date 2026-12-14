import RebuildLimbs
/-! Read the local units from the actual laminar panel. A single live
tip tests containment; no order, child list, or partition is supplied. -/
namespace RebuildChildren
open Lean.Grind ParityBud ParityConnectGate RebuildGeometry RebuildMove
  RebuildLimbs

def strict (w : World) (j k : Nat) :=
  decide (j ≠ k) && w.S k (tip w j)

def descendants (w : World) (H : Nat) :=
  w.keys.filter (fun j => strict w j H)

def children (w : World) (H : Nat) :=
  let ds := descendants w H
  ds.filter (fun j => !(ds.any (strict w j)))

def InhabitedKeys (w : World) :=
  ∀ k ∈ w.keys, ∃ i ∈ ends w.G, w.S k i = true

variable {w : World} {H i j k l : Nat} {ks : List Nat}

theorem test (lam : Laminar w.S w.keys) (hj : j ∈ w.keys) (hk : k ∈ w.keys) :
    w.S k (tip w j) = true ↔ Below w.S j k := by
  constructor
  · intro inside
    by_cases e : j = k
    · subst j; exact fun _ h => h
    rcases lam _ hj _ hk with low|high|apart
    · exact low
    · exact False.elim (Bool.false_ne_true
        ((ancestorNot hj hk e high (tipSlot _ _)).symm.trans inside))
    exact False.elim (Bool.false_ne_true ((apart _ (sides hj).1).symm.trans inside))
  exact fun low => low _ (sides hj).1

theorem strict_iff (lam : Laminar w.S w.keys) (hj : j ∈ w.keys) (hk : k ∈ w.keys) :
    strict w j k = true ↔ j ≠ k ∧ Below w.S j k := by
  rw [strict,Bool.and_eq_true,decide_eq_true_eq,test lam hj hk]

theorem lower (lam : Laminar w.S w.keys) (hh : H ∈ w.keys) :
    j ∈ descendants w H ↔ j ∈ w.keys ∧ j ≠ H ∧ Below w.S j H := by
  rw [descendants,List.mem_filter]
  exact ⟨fun ⟨m,h⟩ => ⟨m,(strict_iff lam m hh).mp h⟩,
    fun ⟨m,h⟩ => ⟨m,(strict_iff lam m hh).mpr h⟩⟩

theorem child_iff (lam : Laminar w.S w.keys) (hh : H ∈ w.keys) :
    j ∈ children w H ↔ j ∈ descendants w H ∧
      ∀ k ∈ descendants w H, Below w.S j k → k = j := by
  simp only [children,List.mem_filter,Bool.not_eq_true',List.any_eq_false]
  constructor
  · rintro ⟨m,n⟩
    refine ⟨m,?_⟩
    intro k hk low
    apply Classical.byContradiction
    intro ne
    exact n _ hk ((strict_iff lam ((lower lam hh).mp m).1 ((lower lam hh).mp hk).1).mpr
      ⟨Ne.symm ne,low⟩)
  rintro ⟨m,n⟩
  refine ⟨m,?_⟩
  intro k hk h
  obtain ⟨ne,low⟩ := (strict_iff lam ((lower lam hh).mp m).1 ((lower lam hh).mp hk).1).mp h
  exact ne (n _ hk low).symm

theorem comparable (lam : Laminar w.S w.keys) (hk : k ∈ w.keys) (hl : l ∈ w.keys)
    (x : w.S k i = true) (y : w.S l i = true) :
    Below w.S k l ∨ Below w.S l k := by
  rcases lam _ hk _ hl with low|high|apart
  · exact .inl low
  · exact .inr high
  exact False.elim (Bool.false_ne_true ((apart _ x).symm.trans y))

theorem anti (hk : k ∈ w.keys) (hl : l ∈ w.keys)
    (a : Below w.S k l) (b : Below w.S l k) : k = l := by
  apply Classical.byContradiction
  intro ne
  have inside := a _ (sides hk).1
  exact Bool.false_ne_true ((ancestorNot hk hl ne b (tipSlot _ _)).symm.trans inside)

theorem greatest (lam : Laminar w.S w.keys) (hj : j ∈ w.keys) (sub : ks ⊆ w.keys) :
    ∃ k, (k = j ∨ k ∈ ks) ∧ Below w.S j k ∧ ∀ l ∈ ks, Below w.S j l → Below w.S l k := by
  induction ks with
  | nil => exact ⟨j,.inl rfl,fun _ h => h,by simp⟩
  | cons x xs ih =>
    have hx := sub (List.mem_cons_self (a:=x))
    have tail : xs ⊆ w.keys := fun _ m => sub (List.mem_cons_of_mem _ m)
    obtain ⟨k,m,low,top⟩ := ih tail
    have hk : k ∈ w.keys := by
      rcases m with rfl|h
      · exact hj
      exact tail h
    by_cases ge : Below w.S k x
    · refine ⟨x,.inr List.mem_cons_self,fun _ h => ge _ (low _ h),?_⟩
      intro l hl h
      rcases List.mem_cons.mp hl with rfl|t
      · exact fun _ m => m
      exact fun _ r => ge _ (top _ t h _ r)
    refine ⟨k,m.imp_right (List.mem_cons_of_mem _),low,?_⟩
    intro l hl h
    rcases List.mem_cons.mp hl with rfl|t
    · exact (comparable lam hk hx (low _ (sides hj).1) (h _ (sides hj).1)).resolve_left ge
    exact top _ t h

theorem limbs (lam : Laminar w.S w.keys) (hh : H ∈ w.keys) (live : InhabitedKeys w) :
    Limbs w H (children w H) := by
  have base : ∀ k ∈ children w H, k ∈ w.keys ∧ k ≠ H ∧ Below w.S k H :=
    fun _ m => (lower lam hh).mp ((child_iff lam hh).mp m).1
  refine ⟨hh,fun _ m => (base _ m).1,fun _ m => (base _ m).2,?_,?_,?_,lam,
    fun _ m => live _ (base _ m).1⟩
  · exact List.filter_sublist.nodup (List.filter_sublist.nodup w.unique)
  · intro k hk l hl i x y
    obtain ⟨mk,maxK⟩ := (child_iff lam hh).mp hk
    obtain ⟨ml,maxL⟩ := (child_iff lam hh).mp hl
    rcases comparable lam (base _ hk).1 (base _ hl).1 x y with low|high
    · exact (maxK _ ml low).symm
    exact maxL _ mk high
  intro j hj ne low
  have sub : descendants w H ⊆ w.keys := fun _ h => ((lower lam hh).mp h).1
  obtain ⟨k,m,bound,top⟩ := greatest lam hj sub
  have hk : k ∈ descendants w H := by
    rcases m with rfl|t
    · exact (lower lam hh).mpr ⟨hj,ne,low⟩
    exact t
  refine ⟨k,(child_iff lam hh).mpr ⟨hk,?_⟩,bound⟩
  intro l hl g
  exact anti (sub hl) (sub hk) (top _ hl (fun _ m => g _ (bound _ m))) g

#print axioms test
#print axioms strict_iff
#print axioms lower
#print axioms child_iff
#print axioms comparable
#print axioms anti
#print axioms greatest
#print axioms limbs

end RebuildChildren
