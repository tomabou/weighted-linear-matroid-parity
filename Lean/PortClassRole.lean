import PortClassSource
import PortRecordAxis
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Strict row and column orders determine the *exact* input of the
stable sorting network, not only the unordered sets. -/
namespace PortClass
open Lean.Grind ParityMachine ParityCode ParityRectRun PortChart
open PortRoster (Roster Slot)
open PeelArray (Block)
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {F P : Type} {x y z : Ctrl F P} {u : Input F P}
    {M B Q T i j k A p q l d : Nat} {r : Roster} {g : Nat→Nat}
    {plus row : Bool} {L : List Nat}

open PortRoster (Shows)
open PortRecordBank (labels chosen)
variable {R C : List Nat} {z' : FiveScan.Task Nat Nat P F}

def encode (z : FiveScan.Task Nat Nat P F) (i : Nat) : Nat :=
  if z.g.role i=.plus then 1 else if z.g.role i=.idle then 2 else 0

theorem active (z : FiveScan.Task Nat Nat P F) (i : Nat) (plus row : Bool) :
    chosen z plus row i=true ↔ z.g.pos i=row ∧ encode z i=role plus := by
  cases h : z.g.role i <;> cases plus <;> simp [PortRecordBank.chosen,FiveScan.high,encode,role,h]

theorem orderedLabels {z : FiveScan.Task Nat Nat P F} (axes : z.xs=R++C)
    (pos : ∀ i,z.g.pos i=decide (i∈R)) (apart : ∀ i,i∈R→i∈C→False)
    (hr : R.Pairwise (· < ·)) (hc : C.Pairwise (· < ·)) (plus row : Bool) :
    (labels z plus row).Pairwise (· < ·) := by
  rw [labels,axes,List.filter_append]
  cases row with
  | false =>
    have a : R.filter (chosen z plus false)=[] := by
      apply List.filter_eq_nil_iff.mpr
      intro i hi m
      have e := (active _ _ _ _).mp m
      simp [pos,hi] at e
    rw [a,List.nil_append]
    exact hc.filter _
  | true =>
    have a : C.filter (chosen z plus true)=[] := by
      apply List.filter_eq_nil_iff.mpr
      intro i hi m
      have e := ((active _ _ _ _).mp m).1
      rw [pos] at e
      exact apart _ (of_decide_eq_true e) hi
    rw [a,List.append_nil]
    exact hr.filter _

theorem exactLabels {z : FiveScan.Task Nat Nat P F} (axes : z.xs=R++C)
    (pos : ∀ i,z.g.pos i=decide (i∈R)) (nd : (R++C).Nodup)
    (hr : R.Pairwise (· < ·)) (hc : C.Pairwise (· < ·))
    (cover : ∀ i,i∈R++C→i<M) (slots : Shows M r false R C)
    (words : ∀ i,i<M→g i=encode z i) (plus row : Bool) :
    group M r g plus row=labels z plus row := by
  have apart (i : Nat) (a : i∈R) (b : i∈C) : False := (List.nodup_append.mp nd).2.2 i a i b rfl
  have eq (i : Nat) : i∈group M r g plus row ↔ i∈labels z plus row := by
    rw [member,labels,List.mem_filter,axes,active,pos]
    constructor
    · rintro ⟨hi,w,t⟩
      rw [words i hi] at w
      cases row with
      | false =>
        have c := (slots.cols i hi).mp t
        exact ⟨List.mem_append.mpr (.inr c),decide_eq_false (fun h=>apart i h c),w⟩
      | true =>
        have d := (slots.rows i hi).mp t
        exact ⟨List.mem_append.mpr (.inl d),decide_eq_true d,w⟩
    rintro ⟨m,e,w⟩
    have hi := cover i m
    refine ⟨hi,(words i hi).trans w,?_⟩
    cases row with
    | false =>
      apply (slots.cols i hi).mpr
      exact (List.mem_append.mp m).resolve_left (of_decide_eq_false e)
    | true => exact (slots.rows i hi).mpr (of_decide_eq_true e)
  have nd₁ : (group M r g plus row).Nodup := List.nodup_range.filter _
  have nd₂ : (labels z plus row).Nodup := by
    rw [labels,axes]
    exact nd.filter _
  have perm : (group M r g plus row).Perm (labels z plus row) :=
    ParityAcyclic.full nd₂ (fun i m=>(eq i).mpr m)
      (FiveScanCost.capacity nd₁ (fun i m=>(eq i).mp m))
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ l h=>False.elim (Nat.not_lt_of_ge (Nat.le_of_lt l) h))
    (ordered _ _ _ _ _) (orderedLabels axes pos apart hr hc plus row) perm

#print axioms active
#print axioms orderedLabels
#print axioms exactLabels
end PortClass
