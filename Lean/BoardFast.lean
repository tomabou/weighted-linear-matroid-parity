import BoardPair
import FiveScanFast
import FiveScanOuter
/-!
Desk-to-fast-scan bridge. In particular the physical shelf, not an
older real-basis flag on a dummy, determines the side used by a lookup.
The stop case certifies that neither the cap nor any positive-slack
nonzero position fires. No deadline is supplied to the routine.
-/
namespace ForestLine.Executable.Desk
open Lean.Grind ParityCode ParityPrice ParityGuard
variable {F P : Type} (a : Desk F P) (cap : Option (Lex P))

def task : FiveScan.Task Nat Nat (Lex P) F where
  g := {a.s.g with pos := fun i => decide (i ∈ a.shelf.rows)}
  xs := a.shelf.axes
  M := a.shelf.M
  cap := cap

variable [Field F]

theorem support (v : a.shelf.Sparse) : FiveScan.Support (a.task cap) := by
  intro i j nz
  obtain ⟨l,r⟩ := v.2 i j nz
  have no : j ∉ a.shelf.rows := fun h => (List.nodup_append.mp v.1).2.2 j h j r rfl
  exact ⟨List.mem_append_left _ l,List.mem_append_right _ r,decide_eq_true l,decide_eq_false no⟩

variable [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] [Std.IsLinearOrder P] [OrderedAdd P]

def fast := FiveScanFast.run (a.task cap)

def timed (sc : Scalars P) := (a.fast cap).1.time.map (half sc)

def runFast (sc : Scalars P) := (a.timed cap sc).map (fun δ => (δ,a.bump δ))

variable {a cap} {sc : Scalars P} {δ : Lex P}

theorem exactly (box : a.shelf.Sparse) :
    a.timed cap sc = some δ ↔ First a.s.g (fun s => cap = some s) a.shelf.M (δ+δ) := by
  rw [timed,fast,(FiveScanFast.agree _).1,Option.map_eq_some_iff]
  have sup := support a cap box
  constructor
  · rintro ⟨t,m,rfl⟩
    rw [halves]
    exact FiveScan.correct _ sup m
  intro e
  obtain ⟨t,r,lt⟩ := FiveScan.minimum (a.task cap) sup e.1
  have eq := FiveScan.correct _ sup r
  have le : δ+δ ≤ t := e.2 _ eq.1
  have halfEq := halves sc t
  exact ⟨t,r,by grind only⟩

theorem ended (box : a.shelf.Sparse) :
    a.timed cap sc = none ↔ ∀ t, ¬ Fires a.s.g (fun s => cap = some s) a.shelf.M t := by
  rw [timed,fast,(FiveScanFast.agree _).1,Option.map_eq_none_iff]
  have sup := support a cap box
  refine ⟨fun none => FiveScan.impossible _ sup none,?_⟩
  intro done
  cases m : (FiveScan.run (a.task cap)).time with
  | none => rfl
  | some v => exact False.elim (done v (FiveScan.correct _ sup m).1)

theorem receipt (box : a.shelf.Sparse) (m : a.timed cap sc = some δ) :
    (FiveScan.run (a.task cap)).time = some (δ+δ) := by
  have valid := (exactly box).mp m
  rw [timed,fast,(FiveScanFast.agree _).1,Option.map_eq_some_iff] at m
  obtain ⟨t,w,rfl⟩ := m
  rw [halves,w]

theorem LiveState.runFast (v : a.LiveState sc) (closed : Closed a.s.g a.shelf.M)
    (capPositive : ∀ t, cap = some t → 0 < t) (m : a.timed cap sc = some δ) :
    a.runFast cap sc = some (δ,a.bump δ) ∧ 0 < δ ∧ (a.bump δ).LiveState sc ∧
      (cap = some (δ+δ) ∨ ¬Closed (a.bump δ).s.g a.shelf.M) := by
  have first := (exactly v.sparse).mp m
  have pos : 0 < δ := by
    rcases first.1 with limit | ⟨i,j,c,r,_⟩
    · have := capPositive _ limit; grind only
    have := c.2.1
    have ge := visible c
    grind only
  refine ⟨?_,pos,v.bump closed pos first,?_⟩
  · rw [Desk.runFast,m]; rfl
  by_cases h : cap = some (δ+δ)
  · exact .inl h
  exact .inr (update_opens first.1 h)

#print axioms fast
#print axioms exactly
#print axioms ended
#print axioms receipt
#print axioms LiveState.runFast
end ForestLine.Executable.Desk
