import PortLaneBook

/-! A live candidate list consists of a cached head followed by the
remaining cursor entries. The empty-cache invariant excludes a hidden
nonempty row; after a physical pop, it is preserved exactly. -/
namespace PortLaneLiveRows
open Lean.Grind PortDeadlineTree
open PortLaneDirectory (replaceAt)
open FiveScanIndex (Tree remaining extract Good)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

def routeList (old : Option Nat) (f : Nat → Nat) (forbid : Nat) (t : Tree Nat Nat) :=
  old.toList ++ remaining f forbid t

def contents (old : Route d → Option Nat) (names : Route d → Nat → Nat)
    (forbid : Route d → Nat) (trees : Route d → Tree Nat Nat) (r : Route d) :=
  routeList (old r) (names r) (forbid r) (trees r)

theorem next {t : Tree Nat Nat} {f : Nat → Nat} (k : Nat) (g : Good f t) (head : Nat) :
    routeList (extract f k t).1 f k (extract f k t).2=(routeList (some head) f k t).tail := by
  obtain ⟨_,cursor,tail,_⟩ := FiveScanIndex.popped f k g
  rw [routeList,routeList,cursor,tail]
  cases remaining f k t <;> rfl

structure Model (old : Route d → Option Nat) (names : Route d → Nat → Nat)
    (forbid : Route d → Nat) (trees : Route d → Tree Nat Nat)
    (safe : Route d → Nat → Prop) : Prop where
  live : ∀ r, old r=none → remaining (names r) (forbid r) (trees r)=[]
  ids : ∀ r i, i∈contents old names forbid trees r → safe r i

theorem Model.advance
    {old : Route d → Option Nat} {names : Route d → Nat → Nat} {forbid : Route d → Nat}
    {trees : Route d → Tree Nat Nat} {safe : Route d → Nat → Prop} {r : Route d} {head : Nat}
    (state : Model old names forbid trees safe) (found : old r=some head) (legal : Good (names r) (trees r)) :
    Model (fun q => if q=r then (extract (names r) (forbid r) (trees r)).1 else old q)
      names forbid (replaceAt trees r (extract (names r) (forbid r) (trees r)).2) safe := by
  refine ⟨?_,?_⟩
  · intro q blank
    by_cases h : q=r
    · subst q
      simp only [ite_true,replaceAt] at blank ⊢
      exact PortLaneSeries.exhausted _ legal blank
    · simp only [ite_eq_right h,replaceAt] at blank ⊢
      exact state.live q blank
  · intro q i belongs
    by_cases h : q=r
    · subst q
      unfold contents at belongs
      simp only [ite_true,replaceAt,next _ legal head] at belongs
      exact state.ids r i (by
        unfold contents
        rw [found]
        exact List.mem_of_mem_tail belongs)
    · simp only [contents,ite_eq_right h,replaceAt] at belongs
      exact state.ids q i belongs

#print axioms Model.advance
end PortLaneLiveRows
