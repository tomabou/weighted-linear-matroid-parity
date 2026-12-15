import PortChartGaugeNames

/-! Every named block has a genuine gate in that very block. In a plain block the gate determines the line; in a marked block it equals the recorded bud. -/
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
namespace Names
variable {D : Nat} 
variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
variable (base : OpenPhase sc u s w)
    (fork : Fork base.base.armed.ready.live.family x y c)
    (fr : s.desk.shelf.Fresh (s.desk.tag c t b)) (stem : s.desk.s.before c=some r)

include base fork stem
omit [DecidableEq P] in
theorem incoming (key : D∈c.keys s.desk.s.g.block) :
    ∃i q,s.desk.s.g.role i=.plus ∧ s.desk.s.g.block i=D ∧ s.desk.s.prev D=some q := by
  obtain ⟨i,send,same⟩ := fork.points key
  cases e : s.desk.s.prev D with
  | none =>
    have z : s.desk.s.before c=none := (fork.chamber key e).2.2
    exact False.elim (Option.some_ne_none _ (stem.symm.trans z))
  | some q => exact ⟨i,q,send,same,rfl⟩

omit [DecidableEq P] in
theorem gate (key : D∈c.keys s.desk.s.g.block) :
    s.desk.s.gate D∈s.desk.shelf.axes ∧ s.desk.s.g.block (s.desk.s.gate D)=D := by
  obtain ⟨i,q,send,e,prev⟩ := incoming base fork stem key
  subst D
  have v := base.base.armed.ready.live
  have port := v.book.entrance send prev
  exact ⟨v.bound _ port.1,port.2⟩

omit [DecidableEq P] in
theorem markedGate (key : D∈c.keys s.desk.s.g.block) (m : s.mark D=some d) :
    s.desk.s.gate D=d := by
  obtain ⟨i,q,send,e,prev⟩ := incoming base fork stem key
  subst D
  exact base.base.markedGate base.forward send prev m

omit [DecidableEq P] in
theorem plainGate (key : D∈c.keys s.desk.s.g.block) (m : s.mark D=none) :
    ∀i∈s.desk.shelf.axes,s.desk.s.g.block i=D ↔ i/2=s.desk.s.gate D/2 := by
  obtain ⟨axis,same⟩ := gate base fork stem key
  obtain ⟨e,me,tiny⟩ := base.base.plain.tiny _ axis (same.symm ▸ m)
  obtain ⟨j,rfl⟩ := PortPivot.aligned base.even e me
  have atG := (tiny _ axis).mp rfl
  change s.desk.s.gate D=2*j ∨ s.desk.s.gate D=2*j+1 at atG
  intro i mi
  have t := tiny i mi
  rw [same] at t
  change _ ↔ i=2*j ∨ i=2*j+1 at t
  rw [t]
  omega

theorem back (key : D∈c.keys s.desk.s.g.block) :
    invert s w (name s w D)=D := by
  unfold name
  cases m : s.mark D with
  | some d =>
    obtain ⟨j,mj,eq,_,_⟩ := markTop base m
    subst d
    dsimp only
    rw [found base mj,invert,ite_eq_left (show (2*j+1)%2=1 by omega),show (2*j+1)/2=j by omega]
    exact (base.base.escrow.marks _ _ m).2.1
  | none =>
    have axis := (gate base fork stem key).1
    have same := (gate base fork stem key).2
    obtain ⟨e,me,tiny⟩ := base.base.plain.tiny _ axis (same.symm ▸ m)
    obtain ⟨j,rfl⟩ := PortPivot.aligned base.even e me
    have atG := (tiny _ axis).mp rfl
    change s.desk.s.gate D=2*j ∨ s.desk.s.gate D=2*j+1 at atG
    have h : s.desk.s.gate D/2=j := by omega
    have real := Desk.realAxis (base.base.armed.ready.table.part.subset (bothEnds me).1)
    dsimp only
    rw [h,invert,ite_eq_right (show (2*j)%2≠1 by omega),show 2*j/2=j by omega]
    exact ((tiny _ real).mpr (.inl rfl)).trans same

#print axioms markedGate
#print axioms plainGate
#print axioms back
end Names
end Gauge
end Reopen
end Exit
end PortChart

