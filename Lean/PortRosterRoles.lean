import PortRosterEvent
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Birth and retirement act on one row slot and one column slot.
Source clips, grafts, changes of order, and rewiring can leave the same
slot classes. The statement is invariant under separate permutations. -/
namespace PortRoster
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud PortPivot
open PortEvent hiding flags
open ParityPriceDigits (count)
open TensorBlocks (Table)
open StencilPort (header)
open StencilStartup (directory)
open StencilRelink (Buffer)
open PortChart.Replay (Untouched jumped hop hopRun)
set_option maxHeartbeats 480000
set_option maxRecDepth 5000

variable {F P : Type} {u : Input F P} {x y z : Ctrl F P} {t : Table}
variable {R C : List Nat} {N i j : Nat}

namespace Roles
variable {r : Roster} {S T : List Nat}

structure Growth (R C : List Nat) (i j : Nat) (S T : List Nat) : Prop where
  rows : S.Perm (i::R)
  cols : T.Perm (j::C)
  rowFresh : i∉R++C
  colFresh : j∉R++C
  apart : i≠j

structure Notice where
  add : Bool
  row : Nat
  col : Nat

inductive Change : Notice → List Nat → List Nat → List Nat → List Nat → Prop where
  | grow {R C S T : List Nat} {i j : Nat} (g : Growth R C i j S T) : Change ⟨true,i,j⟩ R C S T
  | retire {R C S T : List Nat} {i j : Nat} (g : Growth S T i j R C) : Change ⟨false,i,j⟩ R C S T

def leftClass (on : Bool) (_ : Slot) : Slot := if on then .row else .off
def rightClass (on : Bool) (_ : Slot) : Slot := if on then .col else .off

def Notice.apply (e : Notice) (r : Roster) :=
  edit (edit r e.row (leftClass e.add)) e.col (rightClass e.add)

def Notice.map (e : Notice) (f : Nat → Nat) : Notice := ⟨e.add,f e.row,f e.col⟩

theorem Growth.birth (g : Growth R C i j S T) (s : Shows N r false R C) :
    Shows N ((Notice.mk true i j).apply r) false S T := by
  have ij := g.apart
  have ji := Ne.symm ij
  have a := g.rowFresh
  have b := g.colFresh
  simp only [List.mem_append,_root_.not_or] at a b
  constructor
  · intro k l
    rw [g.rows.mem_iff,List.mem_cons]
    by_cases u : k=i
    · subst k;simp [Notice.apply,edit,ij,leftClass,Slot.rows]
    by_cases v : k=j
    · subst k;simp [Notice.apply,edit,ji,b.1,rightClass,Slot.rows]
    simpa [Notice.apply,edit,u,v] using s.rows k l
  intro k l
  rw [g.cols.mem_iff,List.mem_cons]
  by_cases v : k=j
  · subst k;simp [Notice.apply,edit,rightClass,Slot.cols]
  by_cases u : k=i
  · subst k;simp [Notice.apply,edit,ij,a.2,leftClass,Slot.cols]
  simpa [Notice.apply,edit,u,v] using s.cols k l

theorem Growth.death (g : Growth S T i j R C) (s : Shows N r false R C) :
    Shows N ((Notice.mk false i j).apply r) false S T := by
  have ij := g.apart
  have a := g.rowFresh
  have b := g.colFresh
  simp only [List.mem_append,_root_.not_or] at a b
  constructor
  · intro k l
    by_cases u : k=i
    · subst k;simp [Notice.apply,edit,ij,a.1,leftClass,Slot.rows]
    by_cases v : k=j
    · subst k;simp [Notice.apply,edit,b.1,rightClass,Slot.rows]
    have d := (s.rows k l).trans g.rows.mem_iff
    simpa [Notice.apply,edit,u,v] using d
  intro k l
  by_cases u : k=i
  · subst k;simp [Notice.apply,edit,ij,a.2,leftClass,Slot.cols]
  by_cases v : k=j
  · subst k;simp [Notice.apply,edit,b.2,rightClass,Slot.cols]
  have d := (s.cols k l).trans g.cols.mem_iff
  simpa [Notice.apply,edit,u,v] using d

variable {e : Notice} {f : Nat → Nat}
theorem Change.correct (m : Change e R C S T) (s : Shows N r false R C) :
    Shows N (e.apply r) false S T := by
  cases m with
  | grow g => exact g.birth s
  | retire g => exact g.death s

def InjectiveOn (f : Nat → Nat) (L : List Nat) :=
  ∀ i, i∈L → ∀ j, j∈L → f i=f j → i=j

theorem Growth.transport (g : Growth R C i j S T) (p : InjectiveOn f (S++T)) :
    Growth (R.map f) (C.map f) (f i) (f j) (S.map f) (T.map f) := by
  have left : i∈S++T := List.mem_append_left _ (g.rows.mem_iff.mpr List.mem_cons_self)
  have right : j∈S++T := List.mem_append_right _ (g.cols.mem_iff.mpr List.mem_cons_self)
  have old : R++C⊆S++T := by
    intro l h
    exact (List.mem_append.mp h).elim
      (fun k=>List.mem_append_left _ (g.rows.mem_iff.mpr (List.mem_cons_of_mem _ k)))
      (fun k=>List.mem_append_right _ (g.cols.mem_iff.mpr (List.mem_cons_of_mem _ k)))
  refine ⟨g.rows.map f,g.cols.map f,?_,?_,fun a=>g.apart (p i left j right a)⟩
  · rw [←List.map_append]
    intro h
    obtain ⟨k,l,a⟩ := List.mem_map.mp h
    exact g.rowFresh ((p k (old l) i left a) ▸ l)
  rw [←List.map_append]
  intro h
  obtain ⟨k,l,a⟩ := List.mem_map.mp h
  exact g.colFresh ((p k (old l) j right a) ▸ l)

theorem Change.transport (m : Change e R C S T)
    (before : InjectiveOn f (R++C)) (after : InjectiveOn f (S++T)) :
    Change (e.map f) (R.map f) (C.map f) (S.map f) (T.map f) := by
  cases m with
  | grow g => exact .grow (g.transport after)
  | retire g => exact .retire (g.transport before)

theorem Change.different (m : Change e R C S T) :
    e.row≠e.col ∧
    (e.row∈R++C ∧ e.row∉S++T ∨ e.row∉R++C ∧ e.row∈S++T) ∧
    (e.col∈R++C ∧ e.col∉S++T ∨ e.col∉R++C ∧ e.col∈S++T) := by
  cases m with
  | grow g =>
    exact ⟨g.apart,.inr ⟨g.rowFresh,List.mem_append_left _ (g.rows.mem_iff.mpr List.mem_cons_self)⟩,
      .inr ⟨g.colFresh,List.mem_append_right _ (g.cols.mem_iff.mpr List.mem_cons_self)⟩⟩
  | retire g =>
    exact ⟨g.apart,.inl ⟨List.mem_append_left _ (g.rows.mem_iff.mpr List.mem_cons_self),g.rowFresh⟩,
      .inl ⟨List.mem_append_right _ (g.cols.mem_iff.mpr List.mem_cons_self),g.colFresh⟩⟩

#print axioms Change.correct
#print axioms Change.transport
#print axioms Change.different
end Roles
end PortRoster
