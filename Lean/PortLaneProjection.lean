import PortLaneScanBill
import PortLaneProjectOrder

/-! Reflect the controller's decorated endpoint list into the
reference scan ledger, without charging unvisited pairs. -/
namespace PortLaneProjection
open Lean.Grind
open PortLaneScanRun (Answer)
set_option linter.unusedSectionVars false

variable {A B F : Type} [Field F] [DecidableEq F]

def Answer.map (f : A→B) : Answer A → Answer B
  | .none => .none
  | .hit a => .hit (f a)

theorem mapped (f : A→B) (M : B→F) (xs : List A) :
    (Answer.find M (xs.map f))=Answer.map f (Answer.find (M ∘ f) xs) ∧
    Answer.visits M (xs.map f)=Answer.visits (M ∘ f) xs := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons a as ih =>
    by_cases q : M (f a)=0 <;> simp [Answer.find,Answer.visits,Answer.map,Function.comp_def,q,ih.1,ih.2]

theorem sameValue (f : A→B) (M : B→F) (N : A→F) (xs : List A)
    (fits : ∀ a∈xs, N a=M (f a)) :
    Answer.find M (xs.map f)=Answer.map f (Answer.find N xs) ∧
      Answer.visits M (xs.map f)=Answer.visits N xs := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons a as ih =>
    have e := fits a List.mem_cons_self
    have t := ih (fun a ha => fits a (List.mem_cons_of_mem _ ha))
    by_cases q : M (f a)=0 <;> simp [Answer.find,Answer.visits,Answer.map,q,e,t.1,t.2]

#print axioms sameValue
end PortLaneProjection
