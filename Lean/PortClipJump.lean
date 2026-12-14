import PortClipStep
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The return instruction changes only the program counter. All of
the new session, chart, width, inverse metadata and protected workspace
are carried to the actual returned state. -/
namespace PortClip
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortRoster (Layout Encoded Roster Shows)
open PortRoster.Stem (encode mark)
open PortRosterFuse (Staged clip)
open PortClipVacant (Pair Zero)
open ForestLine (Touch)
open PortPivot (Bid)
open PortBill (physical lines)
open PortFreshPairs (demand)
open PortFreshBank (Loaded Session Meter)
open PortRawPath (Resident)
open PortWalkPath (Prepared)
open PortLedger (Record)
open TensorBlocks (Table)
open ForestLine.Executable (Frontline Desk Shelf Clip Cutout)
open BoardCalendar (Log History)
open FiveStore (Store eval)
set_option maxHeartbeats 1250000
set_option maxRecDepth 5000

variable {F P : Type} {u : Input F P} {t : Table} {d : Bid} {x y z : Ctrl F P}
    {i j k n : Nat} {R C xs ys : List Nat} {r : Roster}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {z₀ z₁ : Record} {q b : Log F P} {sc : Scalars P}
  {L : Type} {A : L→Nat→F} {rs : List L} {E : List Nat} {f g : Frontline F P}
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {v : PortPrefix.Book F P} {s : Store F} {S : Labels}

open PortScanArena (Guard)
open RollKernel (Recipe)
open FiveBound (width)
open PortRankLedger (Added)
variable {l p : Nat}


open PortChart.Replay (Untouched)

omit [DecidableLE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem After.returned (h : After t u d S v s x y r q k ys z₁ sc A rs E f i j) (done : Nat) :
    After t u d S v s x (jump y done) r q k ys z₁ sc A rs E f i j := by
  have stay : Untouched y (jump y done) 10 21 := ⟨fun _ _=>rfl,rfl,rfl,rfl⟩
  have g := PortRoster.Frame.scratch stay t u
  have a := h.prepared.resident
  have l := g.layout a.layout
  have loaded := h.prepared.loaded.roster g
  refine ⟨⟨?_,loaded,h.prepared.meter,h.prepared.matrix⟩,?_,h.path,
    h.progress,h.zero,⟨h.guard.baseOk,h.guard.fixed⟩,h.value,h.result⟩
  · exact ⟨⟨g.tracks a.banks.tracked,g.manifest a.banks.manifest,
      Nat.le_trans (Nat.le_add_right _ _) l.room⟩,g.buffer a.layout a.buffer,
      a.old,g.res.trans a.empty,l,a.data.scratch stay,a.all⟩
  exact ⟨h.session.desk,h.session.armed,h.session.ready.roster g,
    h.session.meter,h.session.cover,h.session.reverse⟩

#print axioms After.returned
end PortClip
