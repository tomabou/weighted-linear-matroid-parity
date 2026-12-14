import PortChartGaugeCarry
import PortChartBornChildren

/-! The natural direct-child registry. Odd numbers name previous marked units. Even numbers name existing bare line IDs. No fresh mathematical choice is required to produce labels or to invert them. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {i j k l r t b d : Nat}


namespace Exit
open ForestLine.Executable (Book Desk Fork Cutout Clip)
open ParityProgressWitness (height)
open ParityPivotDual (col)
open ParityOptimal (pop_append dummy_price)
variable {a : Desk F P} {mark : Nat → Option Nat} {c : Cutout}

open ParityGuard (Role move)
open ParityShieldPort (depth)
open ForestLine (Touch)
open ForestLine.Executable (Frontline)
variable {w : Books P} {δ : Lex P}

open ForestLine.Executable.Desk (Response)
open ParityGuard (Closed)
open ParityDefect (single defect)
variable {s z y : Frontline F P} {u₁ u₂ : Books P} {response : Response}

namespace Reopen
open ParityConnectGate (Below Laminar)
open ForestLine.Executable (Roster)
variable {g : ForestLine.Executable.Shelf F}

namespace Gauge
open ForestLine.Executable (Shelf)
open ForestLine.CutShear (triangle shifted)
open ParityProjection (perform turn clears)
open ParityTight (sep_symm)
variable {routes : Nat→List Nat} {origin : Lex P} {x y : Nat}

open Heritage (Child)
structure NameMap (u : Input F P) (s : Frontline F P) (v : Books P) (k : Nat) (c : Cutout) where
  name : Nat→Nat
  invert : Nat→Nat
  parity : Nat→Bool
  back : ∀ D∈c.keys s.desk.s.g.block,invert (name D)=D
  marked : ∀ j,Child v j k → ∃D∈c.keys s.desk.s.g.block,
    name D=2*j+1 ∧ s.desk.s.gate D=bud v j ∧
    ∀ i, (Ground u v k i ∧ s.desk.s.owner i=D)↔Ground u v j i
  plain : ∀ l,Plain u v k l → ∃D∈c.keys s.desk.s.g.block,
    name D=2*l ∧ s.desk.s.gate D=point l (!parity l) ∧
    ∀ i, (Ground u v k i ∧ s.desk.s.owner i=D)↔i=l

namespace Names

def key (w : Books P) (d : Nat) := (w.cs.find? (fun j=>decide (bud w j=d))).getD 0

def name (s : Frontline F P) (w : Books P) (D : Nat) :=
  match s.mark D with
  | some d => 2*key w d+1
  | none => 2*(s.desk.s.gate D/2)

def invert (s : Frontline F P) (w : Books P) (x : Nat) :=
  if x%2=1 then s.desk.s.g.block (bud w (x/2)) else s.desk.s.g.block (2*(x/2))

def parity (s : Frontline F P) (l : Nat) :=
  decide (s.desk.s.gate (s.desk.s.g.block (2*l))≠2*l)

variable (base : OpenPhase sc u s w)
include base

theorem distinct (m : k∈w.cs) (n : l∈w.cs) (eq : bud w k=bud w l) : k=l := by
  let g := s.desk.shelf
  have lay := base.base.escrow.layout
  have nd := (grouping g.B g.N g.D g.E).nodup_iff.mp base.base.armed.ready.table.sparse.1
  obtain ⟨rd,cd,ne⟩ := List.nodup_append.mp (List.nodup_append.mp nd).2.1
  have ends (j : Nat) (mj : j∈w.cs) : (w.link j).1∈g.D ∧ (w.link j).2∈g.E := by
    have l : w.link j∈w.ds := List.mem_map_of_mem mj
    change g.Layout w.ds at lay
    rw [lay.1,lay.2]
    exact ⟨List.mem_map_of_mem l,List.mem_map_of_mem l⟩
  have rm := ends k m
  have rn := ends l n
  change g.Layout w.ds at lay
  rw [lay.1,dr,Books.ds,List.map_map] at rd
  rw [lay.2,dc,Books.ds,List.map_map] at cd
  unfold bud at eq
  split at eq <;> split at eq
  · exact injection cd m n eq
  · exact False.elim (ne _ rn.1 _ rm.2 eq.symm)
  · exact False.elim (ne _ rm.1 _ rn.2 eq)
  exact injection rd m n eq

theorem found (m : j∈w.cs) : key w (bud w j)=j := by
  unfold key
  cases e : w.cs.find? (fun i=>decide (bud w i=bud w j)) with
  | none =>
    have no := List.find?_eq_none.mp e j m
    exact False.elim (no (decide_eq_true rfl))
  | some i =>
    have hit := List.find?_some e
    exact distinct base (List.mem_of_find?_eq_some e) m (_root_.of_decide_eq_true hit)

#print axioms found
end Names
end Gauge
end Reopen
end Exit
end PortChart

