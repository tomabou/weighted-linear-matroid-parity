import PortChartRackBlock
import PortChartRackSeed

/-! Deterministic initial frame over the freshly installed shelf. Maximal normal gates sleep with their advertised ports; other hidden axes are silent minus labels. Root and bare-pair prices use the original digit basis. -/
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

def H (w : Books P) := height w.sets w.cs w.p w.q

def region (u : Input F P) (w : Books P) (k j : Nat) :=
  block u w (2*j)=grand u+k

/-- The remaining local dictionary requirement uses only each maximal
normal, not any oracle for the later search. `cover` ranges over genuine
exterior incidences and excludes no price ties. -/
structure Dormant (sc : Scalars P) (u : Input F P) (g : ForestLine.Executable.Shelf F)
    (w : Books P) (routes : Nat→List Nat) : Prop where
  inner : ∀ k, Top w k → ∀ i∈routes k,w.sets k i=true
  occupied : ∀ k, Top w k → ∃ i,i∈routes k
  cover : ∀ k, Top w k → ∀ i j,w.sets k i=true → cabin w k j=false →
    Touch g.M i j → i∈routes k
  localPrice : ∀ k, Top w k →
    ∃ n : ForestChain.Node Nat (List.range (grand u)) (region u w k),
      (∀ i,n.live i ↔ i∈routes k) ∧ n.Normal (ForestLine.coeff g.B) ∧
      n.Price sc (H w) (-H w (bud w k))

def roster (w : Books P) (routes : Nat→List Nat) (k : Nat) : Roster :=
  ⟨bud w k,routes k⟩

def bank (w : Books P) (routes : Nat→List Nat) (i : Nat) : Roster :=
  match headKey w i with
  | some k => roster w routes k
  | none => Desk.pairRoster i

def role (u : Input F P) (g : ForestLine.Executable.Shelf F) (w : Books P)
    (routes : Nat→List Nat) (i : Nat) : Role :=
  match headKey w i with
  | some k => if i=bud w k ∨ i∈routes k then .idle else .minus
  | none => if i/2<grand u ∧ single g.B (pair (i/2))=true then .plus else .idle

def desk (u : Input F P) (g : ForestLine.Executable.Shelf F) (w : Books P)
    (origin : Lex P) (routes : Nat→List Nat) : Desk F P :=
  let f : ParityGuard.Frame Nat Nat (Lex P) :=
    ⟨block u w,fun i=>decide (i∈g.rows),role u g w routes,H w⟩
  ⟨g,⟨f,List.range (grand u),ForestLine.coeff g.B,fun j=>block u w (2*j),
     fun _=>none,fun _=>0,fun _=>0,fun i=>decide (f.role i=.plus),origin⟩⟩

def stage (u : Input F P) (g : ForestLine.Executable.Shelf F) (w : Books P)
    (origin : Lex P) (routes : Nat→List Nat) : Frontline F P :=
  ⟨desk u g w origin routes,marker u w,bank w routes⟩

variable {routes : Nat→List Nat} {origin : Lex P}

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem plus : role u g w routes i=.plus ↔
    headKey w i=none ∧ i/2<grand u ∧ single g.B (pair (i/2))=true := by
  unfold role
  cases headKey w i <;> simp <;> grind

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem normalIdle (eq : headKey w i=some k) :
    role u g w routes i=.idle ↔ (roster w routes k).site i := by
  rw [role,eq]
  simp [roster,Roster.site];grind

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem bareIdle (eq : headKey w i=none) :
    role u g w routes i=.idle ∨ role u g w routes i=.plus := by
  simp [role,eq];grind

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem liveBase (eq : role u g w routes i=.plus) : block u w i=i/2 := by
  rw [block,(plus.mp eq).1]

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem disjoint (eq : role u g w routes i=.plus) : block u w i≠grand u+k := by
  rw [liveBase eq]
  have := (plus.mp eq).2.1
  omega

#print axioms plus
#print axioms normalIdle
#print axioms disjoint
end Reopen
end Exit
end PortChart

