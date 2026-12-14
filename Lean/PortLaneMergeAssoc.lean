import PortLaneHeads

/-! Left-biased merge is associative for a total transitive comparison.
Thus two ordered tournament layouts may pad differently while inducing
the same stable global candidate stream. -/
namespace PortLaneMergeAssoc
open Lean.Grind
set_option linter.listVariables false
set_option linter.unusedSectionVars false

variable {A : Type} (le : A → A → Bool)
  (trans : ∀ a b c, le a b → le b c → le a c)
  (total : ∀ a b, le a b ∨ le b a)

include trans total in
theorem assoc (as bs cs : List A) :
    (as.merge bs le).merge cs le=as.merge (bs.merge cs le) le := by
  cases as with
  | nil => simp
  | cons a as =>
    cases bs with
    | nil => simp
    | cons b bs =>
      cases cs with
      | nil => simp
      | cons c cs =>
        by_cases ab : le a b
        · by_cases bc : le b c
          · have ac : le a c := trans _ _ _ ab bc
            rw [List.cons_merge_cons_pos _ _ _ ab,List.cons_merge_cons_pos _ _ _ ac,
                List.cons_merge_cons_pos _ _ _ bc,List.cons_merge_cons_pos _ _ _ ab]
            apply congrArg (List.cons a)
            rw [←List.cons_merge_cons_pos _ _ _ bc]
            exact assoc as (b::bs) (c::cs)
          · by_cases ac : le a c
            · rw [List.cons_merge_cons_pos _ _ _ ab,List.cons_merge_cons_pos _ _ _ ac,
                  List.cons_merge_cons_neg _ _ _ bc,List.cons_merge_cons_pos _ _ _ ac]
              apply congrArg (List.cons a)
              rw [←List.cons_merge_cons_neg _ _ _ bc]
              exact assoc as (b::bs) (c::cs)
            · rw [List.cons_merge_cons_pos _ _ _ ab,List.cons_merge_cons_neg _ _ _ ac,
                  List.cons_merge_cons_neg _ _ _ bc,List.cons_merge_cons_neg _ _ _ ac]
              apply congrArg (List.cons c)
              rw [←List.cons_merge_cons_pos _ _ _ ab]
              exact assoc (a::as) (b::bs) cs
        · by_cases bc : le b c
          · rw [List.cons_merge_cons_neg _ _ _ ab,List.cons_merge_cons_pos _ _ _ bc,
                List.cons_merge_cons_pos _ _ _ bc,List.cons_merge_cons_neg _ _ _ ab]
            apply congrArg (List.cons b)
            exact assoc (a::as) bs (c::cs)
          · have ac : ¬le a c := by
              intro h
              exact ab (trans _ _ _ h ((total c b).resolve_right bc))
            rw [List.cons_merge_cons_neg _ _ _ ab,List.cons_merge_cons_neg _ _ _ bc,
                List.cons_merge_cons_neg _ _ _ bc,List.cons_merge_cons_neg _ _ _ ac]
            apply congrArg (List.cons c)
            rw [←List.cons_merge_cons_neg _ _ _ ab]
            exact assoc (a::as) (b::bs) cs
termination_by as.length+bs.length+cs.length
decreasing_by all_goals simp <;> omega

#print axioms assoc
end PortLaneMergeAssoc
