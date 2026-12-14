import PortPulseForest

/-! Versioned forest labels for an external cap. A retired top key
loses precisely its outgoing claims; its children remain allocated
in the same phase. There is never a dangling incoming claim to a
retired ancestor. -/
namespace PortLedger
open Lean.Grind FiveRoundsLedger FiveScanOuter
set_option maxHeartbeats 3100000

def FamilyDrop (f : Family) (k : Nat) : Family :=
  ⟨f.singles,f.wraps.filter (fun a=>decide (a.1≠k)),
    f.forks.filter (fun a=>decide (a.root≠k))⟩

variable {f : Family} {g k p : Nat}

theorem dropCuts : cuts (FamilyDrop f k)=(cuts f).filter (·≠k) := by
  have mapF {A : Type} (xs : List A) (f : A→Nat) :
      (xs.filter (fun a=>decide (f a≠k))).map f=(xs.map f).filter (·≠k) := by
    induction xs with
    | nil => rfl
    | cons a as ih =>
      simp only [List.filter_cons,List.map_cons]
      rw [←ih]
      split <;> rfl
  simp only [FamilyDrop,cuts,List.filter_append,mapF]

theorem dropBelow : below (FamilyDrop f k)⊆below f := by
  intro i m
  simp only [below,FamilyDrop,List.mem_append,List.mem_map,List.mem_flatMap,List.mem_filter] at m ⊢
  exact m.imp
    (fun ⟨a,⟨old,_⟩,eq⟩=>⟨a,old,eq⟩)
    (fun ⟨a,⟨old,_⟩,eq⟩=>⟨a,old,eq⟩)

theorem dropBelowSub : (below (FamilyDrop f k)).Sublist (below f) := by
  simp only [below,FamilyDrop]
  apply List.Sublist.append
  · exact (List.filter_sublist).map _
  have nested (xs : List Fork) :
      ((xs.filter (fun a=>decide (a.root≠k))).flatMap kids).Sublist (xs.flatMap kids) := by
    induction xs with
    | nil => exact .slnil
    | cons a as ih =>
      by_cases h : a.root≠k
      · simp only [List.filter_cons,decide_eq_true h,ite_true,List.flatMap_cons]
        exact (List.Sublist.refl _).append ih
      simp only [List.filter_cons,decide_eq_false h,Bool.false_eq_true,ite_false,List.flatMap_cons]
      exact ih.trans (List.sublist_append_right _ _)
  exact nested _

theorem memDropNodes (h : p∈nodes f) (ne : p≠k) : p∈nodes (FamilyDrop f k) := by
  simp only [nodes,FamilyDrop,List.mem_append,List.mem_map,List.mem_filter] at h ⊢
  rcases h with (line|⟨a,old,eq⟩)|⟨a,old,eq⟩
  · exact .inl (.inl line)
  · exact .inl (.inr ⟨a,⟨old,decide_eq_true (eq.symm ▸ ne)⟩,eq⟩)
  exact .inr ⟨a,⟨old,decide_eq_true (eq.symm ▸ ne)⟩,eq⟩

theorem Forest.dropTop (h : Forest g f) (top : k∉below f) : Forest g (FamilyDrop f k) := by
  refine ⟨h.leaves,h.once.sublist dropBelowSub,?_ ,?_⟩
  · intro p m
    have old := dropBelow m
    exact memDropNodes (h.owned old) (fun eq=>top (eq ▸ old))
  intro x m
  obtain ⟨a,ma,rfl⟩ := List.mem_map.mp m
  exact h.direct (List.mem_map_of_mem (List.mem_filter.mp ma).1)

theorem keepsOld (m : p∈cuts f) (ne : p≠k) : p∈cuts (FamilyDrop f k) := by
  rw [dropCuts,List.mem_filter]
  exact ⟨m,decide_eq_true ne⟩

theorem noRetired : k∉cuts (FamilyDrop f k) := by
  rw [dropCuts,List.mem_filter]
  exact fun h=>(decide_eq_true_eq.mp h.2) rfl

#print axioms Forest.dropTop
end PortLedger
