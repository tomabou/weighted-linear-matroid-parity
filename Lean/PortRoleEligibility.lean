import PortRoleCircuit
import PortArmEncounter

/-! The old role words and the actual owner records suffice:
on any block on either arm of a forward fold the candidate
bit is recovered, not supplied by a state invariant. -/
namespace PortRole
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open TensorBlocks (Table)
open PortRoster (Roster Encoded Layout)
open PortScanArena (Arena Protected mark)
open StencilPort (header)
open ForestLine.Executable (Desk Frontline)
open PortClip (Circuit noted pending awakening)
open BoardCalendar (Log History)
open PortChart.Exit (Books)
open PortChart.Exit.Sweeper (Clear)
open PortPulse (Archive wakeAt)
open PortPivot (Bid)
open FiveStore (Store)
open PortLedger (Record)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {d : Bid} {x y z : Ctrl F P}
    {i j k n R : Nat} {xs : List Nat} {r : Roster}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {z₀ : Record} {q : Log F P} {sc : Scalars P}
  {L : Type} {A : L→Nat→F} {rs : List L} {E : List Nat} {f : Frontline F P}
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {v : PortPrefix.Book F P} {s : Store F} {S : Labels} {w : Books P} {archive : Archive}
open PortClockShift (code)
open ForestLine.Executable (Book Cutout Fork Shelf)
open PortChart.Exit (OpenPhase)
open PortArm (pointer slot owner)
variable {c : Cutout} {T B N m b a g : Nat}

theorem candidate (p : OpenPhase sc u f w) (here : i∈f.desk.shelf.axes)
    (sender : f.desk.s.g.role a=.plus) (same : f.desk.s.g.block i=f.desk.s.g.block a) :
    f.desk.s.candidate i=true ↔ f.desk.s.g.role i=.plus ∨
    f.desk.s.prev (f.desk.s.g.block i)≠none ∧ i=f.desk.s.gate (f.desk.s.g.block i) := by
  have live := p.base.armed.ready.live
  rw [same]
  constructor
  · intro good
    cases e : f.desk.s.prev (f.desk.s.g.block a) with
    | none =>
      rcases live.book.card _ sender with ⟨n,h⟩|⟨d,n,h⟩
      · exact .inl ((h.names i).mp (((h.ports i).mp ⟨good,same⟩).resolve_right
          (fun t=>t.1 e))).1
      exact (h.parent e).elim
    | some r =>
      have act := p.base.armed.ready.active _ _ sender e
      cases m : f.mark (f.desk.s.g.block a) with
      | none =>
        rw [m] at act
        obtain ⟨pass,bg,_⟩ := live.receives sender e
        have gate := (sameLine act (live.live sender) pass.1).mp bg
        have gmate := gate.resolve_left (fun eq=>pass.2.2 (eq.symm ▸ sender))
        rcases (sameLine act (live.live sender) here).mp same with rfl|b
        · exact .inl sender
        exact .inr ⟨by simp,b.trans gmate.symm⟩
      | some d =>
        rw [m] at act
        have minus := p.forward _ _ m
        have gate := act.2.resolve_right (fun eq=>by
          rw [eq.1,sender] at minus; contradiction)
        by_cases eq : i=d
        · exact .inr ⟨by simp,eq.trans gate.symm⟩
        have cmp := p.base.ports.sweep _ _ m i here same eq (.inl good)
        rw [minus] at cmp
        exact .inl cmp
  rintro (pos|⟨existsP,eq⟩)
  · exact live.book.candidate pos
  cases ep : f.desk.s.prev (f.desk.s.g.block a) with
  | none => exact (existsP ep).elim
  | some r => rw [eq]; exact (live.book.entrance sender ep).1

theorem armCandidate (p : OpenPhase sc u f w)
    {A : ParityUnits.Units f.desk.s.g Nat} (fork : Fork A j k c)
    (here : i∈f.desk.shelf.axes)
    (active : f.desk.s.activeKey c (f.desk.s.g.block i)) :
    f.desk.s.candidate i=true ↔ f.desk.s.g.role i=.plus ∨
    f.desk.s.prev (f.desk.s.g.block i)≠none ∧ i=f.desk.s.gate (f.desk.s.g.block i) := by
  obtain ⟨a,send,e⟩ := fork.points active
  exact candidate p here send e.symm

#print axioms candidate
#print axioms armCandidate

end PortRole
