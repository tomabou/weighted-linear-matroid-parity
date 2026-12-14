import PortLaneRoutes
import PortLaneProjectOrder

/-! Build the mathematical lane tree from the exact numbered physical
slots. Its valid cache is uniquely determined by its leaf cells. -/
namespace PortLaneCanonical
open Lean.Grind PortDeadlineTree PortLaneHeads
open PortLaneRoutes (ordinal routeAt)
set_option linter.listVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {K A : Type}

def aux : (d : Nat) → (Route d → Nat) → (Route d → List (K×A)) → Lanes K A d
  | 0, p, c => .leaf (p .here) (c .here)
  | d+1, p, c =>
    .fork (aux d (fun r => p (.left r)) (fun r => c (.left r)))
      (aux d (fun r => p (.right r)) (fun r => c (.right r)))

def make (base : Nat) (c : Route d → List (K×A)) : Lanes K A d :=
  aux d (PortLaneLayout.record base) c

theorem auxSlot (p : Route d → Nat) (c : Route d → List (K×A)) (r : Route d) :
    (aux d p c).slot r=p r := by
  induction r <;> simp [aux,Lanes.slot, *]

theorem auxColumn (p : Route d → Nat) (c : Route d → List (K×A)) (r : Route d) :
    (aux d p c).column r=c r := by
  induction r <;> simp [aux,Lanes.column, *]

theorem slot (base : Nat) (c : Route d → List (K×A)) (r : Route d) :
    (make base c).slot r=PortLaneLayout.record base r := auxSlot _ _ _

theorem column (base : Nat) (c : Route d → List (K×A)) (r : Route d) :
    (make base c).column r=c r := auxColumn _ _ _

variable [LE K] [DecidableLE K] [Std.IsLinearOrder K]

theorem headAt (base : Nat) (c : Route d → List (K×A)) (r : Route d) :
    (make base c).heads.at r=(c r).head?.map (fun a => (a.1,PortLaneLayout.record base r)) := by
  rw [Lanes.at,slot,column]

theorem headValid (base : Nat) (c : Route d → List (K×A)) : (make base c).heads.Valid :=
  (make base c).valid

theorem cacheExt (a b : Tree K d) (ha : a.Valid) (hb : b.Valid)
    (leaf : ∀ r, a.at r=b.at r) : a=b := by
  induction a with
  | leaf v =>
    cases b
    have raw := leaf .here
    exact congrArg Tree.leaf raw
  | fork k l r il ir =>
    cases b with
    | fork j m n =>
      have sameL := il m ha.2.1 hb.2.1 (fun q => leaf (.left q))
      have sameR := ir n ha.2.2 hb.2.2 (fun q => leaf (.right q))
      subst m n
      have eq := ha.1.trans hb.1.symm
      exact congrArg (fun b => Tree.fork b l r) eq

theorem heads_eq (base : Nat) (c : Route d → List (K×A)) (t : Tree K d) (valid : t.Valid)
    (raw : ∀ r, t.at r=(c r).head?.map (fun a => (a.1,PortLaneLayout.record base r))) :
    t=(make base c).heads :=
  cacheExt t (make base c).heads valid (headValid base c)
    (fun r => (raw r).trans (headAt base c r).symm)

theorem numbered (p : Route d → Nat) (c : Route d → List (K×A)) :
    PortLaneOrder.columns (aux d p c)=
      (List.range (2^d)).map (fun i => (c (routeAt d i)).map (fun a => ((a.1,p (routeAt d i)),a.2))) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [aux,PortLaneOrder.columns]
    rw [ih,ih,Nat.pow_succ,Nat.mul_two,List.range_add,List.map_append,List.map_map]
    congr 1
    · apply List.map_congr_left
      intro i mem
      have h := List.mem_range.mp mem
      simp [routeAt,h]
    · apply List.map_congr_left
      intro i _
      have h : ¬(2^d+i<2^d) := by omega
      simp [routeAt,h]

theorem columns (base : Nat) (c : Route d → List (K×A)) :
    PortLaneOrder.columns (make base c)=
      (List.range (2^d)).map (fun i => (c (routeAt d i)).map (fun a => ((a.1,base+6*i),a.2))) := by
  rw [make,numbered]
  apply List.map_congr_left
  intro i hi
  rw [PortLaneRoutes.indexed base i (List.mem_range.mp hi)]

theorem projected (base : Nat) (c : Route d → List (K×A)) :
    (PortLaneOrder.columns (make base c)).map (List.map Prod.snd)=
      (List.range (2^d)).map (fun i => (c (routeAt d i)).map Prod.snd) := by
  rw [columns,List.map_map]
  apply List.map_congr_left
  intro i _
  simp [List.map_map,Function.comp_def]

#print axioms heads_eq
#print axioms columns
#print axioms projected
end PortLaneCanonical
