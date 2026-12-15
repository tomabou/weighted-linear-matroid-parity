import PeelBoard
import PeelImage
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The specification of first row and first column determines the
cut positions in the actual contiguous arrays. In particular, zero
degree cannot be mistaken for degree one. -/
namespace PeelCut
open Lean.Grind PortForcedMatch PeelBoard ParityNonzero
open FiveStore (Store eval)
open PeelImage (scope)
variable {F : Type} [Field F] [DecidableEq F] {s : Store F}
  {m : Nat → Nat} {R C S T : List Nat} {i j : Nat}

omit [Field F] [DecidableEq F] in
theorem erased {a b : List Nat} (h : S.Nodup) (eq : S=a++i::b) :
    S.erase i=a++b := by
  subst S
  have no : i∉a := fun x => (List.nodup_append.mp h).2.2 i x i List.mem_cons_self rfl
  rw [List.erase_append_right _ no,List.erase_cons_head]

theorem pos (w : Only (eval s) R C m) (p : Window m R S T) (hi : i∈S) :
    0<degree (eval s) i T :=
  List.length_pos_of_mem (List.mem_filter.mpr
    ⟨col_live p hi,decide_eq_true (w.1.row i (p.sub hi)).2.2⟩)

theorem raw (choice : (counts (eval s) S T).find? (fun v => v.2==1) =
    some (i,degree (eval s) i T)) :
    S.find? (fun k => degree (eval s) k T==1)=some i := by
  simp only [counts,List.find?_map,Function.comp_def] at choice
  cases h : S.find? (fun k => degree (eval s) k T==1) with
  | none => simp [h] at choice
  | some k => simp [h] at choice;rw [choice.1]

theorem existsCut (N a b : Nat) (w : Only (eval s) R C m) (p : Window m R S T)
    (row : (counts (eval s) S T).find? (fun v => v.2==1)=some (i,degree (eval s) i T))
    (col : T.find? (lit (eval s) i)=some j) :
    Nonempty (Cut (scope s N a b) S T i j) := by
  obtain ⟨one,l,r,rl,first⟩ := List.find?_eq_some_iff_append.mp (raw row)
  obtain ⟨hit,u,v,cl,none⟩ := List.find?_eq_some_iff_append.mp col
  refine ⟨⟨l,r,u,v,rl,cl,erased p.rows rl,erased p.cols cl,?_,beq_iff_eq.mp one,?_,hit⟩⟩
  · intro k hk
    have hp := pos w p (show k∈S by rw [rl];exact List.mem_append.mpr (.inl hk))
    have no := first k hk
    simp at no
    change 1<degree (eval s) k T
    omega
  intro k hk
  have neg := none k hk
  simpa [scope] using neg

#print axioms existsCut
end PeelCut
