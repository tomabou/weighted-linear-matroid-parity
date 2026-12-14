import PortArmDecodePath
import PortArmCollapse
import PortChartExchange
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The finite classifier is extensionally the root relation of the
abstract sender forest. The matching outlet receives the ordered
untrimmed words; the contracting outlet receives the trimmed fork.
No equality of raw labels is used in place of equality of root blocks. -/
namespace PortClip
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortRoster (Layout Encoded Roster Shows)
open PortRoster.Stem (encode)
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

open PortScanArena (Guard Arena mark)
open RollKernel (Recipe)
open FiveBound (width)
open PortRankLedger (Added)
variable {l p R : Nat}


open PortArm (Directory Marked Window)
open PortArm.Donor (Stage Tagged Parcel)
open PortChart.Exit.Sweeper (Complete)
open PortChart.Exit.Sweeper.Evict (roster Trace Stable paired observed)
open PortChart.Exit (Network Books)
open ForestLine.Executable.Desk (Response)
open PortScanArena (location)
open StencilPort (header)
open PortPulseRetire (retired)
variable {ds : List Nat} {post : Store F} {w : Books P} {γ : Nat}

open PortPrefix (size spent diff Extends)
open PortTracked (front back body)
open PortNativePC (install beginAt segment)
open PortDispatchSteps (total)
open PortController (step)
open PortPulseRetire (edge)
variable {reject ret done c deg : Nat} {left right gap tail : Program} {price : Cmd}
open PortPulse (Archive Names waiting book renameAt)
open PortChart.Exit (OpenPhase)
open PortChart.Exit.Sweeper (Clear)
variable {archive : Archive}
open PortArm.Stack (rootPair readPair readFork)
open ForestLine.Executable (Diary Fork)
open ParitySenderTrack (root)
open PortChart.Exit (Cards graph)
open PortPivot (normalized)
open ParityDefect (defect)
open ParityBridge ParityBud ParityBare ParityLayout
variable {words : Diary}

namespace Tested
variable (h : Tested t u R d S v s x y r q xs archive sc A rs E f w z₀ i j)
include h

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem paths : readPair y=rootPair f.desk i j :=
  h.cursor.decoded h.circuit.owners.slots

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem wordsRead (d : Diary) : PortArm.Stack.word d y=d.walk f.desk i j :=
  h.cursor.word h.circuit.owners.slots d

theorem classify (meet : f.desk.meet=some (i,j)) :
    let b := h.circuit.session.armed.ready.live.family
    (y.index 18=1 ↔ root b i=root b j) ∧
    (y.index 18=0 ↔ root b i≠root b j) := by
  intro b
  have v := h.circuit.session.armed.ready.live
  obtain ⟨_,l,m⟩ := (v.found meet).1
  have a : f.desk.ancestorAt i=root b i := v.ancestorRead l
  have c : f.desk.ancestorAt j=root b j := v.ancestorRead m
  rw [h.flag,a,c]
  by_cases e : root b i=root b j <;> simp [e]

theorem commonRoot (meet : f.desk.meet=some (i,j)) (same : y.index 18=1) :
    Fork h.circuit.session.armed.ready.live.family i j (readFork f.desk.s.g.block y) := by
  have eq : f.desk.ancestorAt i=f.desk.ancestorAt j := by
    apply Decidable.byContradiction
    intro no
    rw [h.flag,if_neg no] at same
    contradiction
  have own : Directory (mark u.n R) (physical u.n) y f.desk.s := by
    rw [←h.circuit.session.desk];exact h.circuit.owners
  rw [h.cursor.fork own.slots]
  exact h.circuit.session.armed.ready.live.forkRead meet eq

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem apart (diff : y.index 18=0) : f.desk.ancestorAt i≠f.desk.ancestorAt j := by
  intro eq
  rw [h.flag,if_pos eq] at diff
  contradiction

theorem separate (meet : f.desk.meet=some (i,j)) (diff : y.index 18=0)
    (cards : Cards u f w words) :
    let b := w.patch f.desk (PortArm.Stack.word words y)
    Basis (normalized u) u.rows b.B' ∧ defect b.B (graph u) = defect b.B' (graph u)+2 ∧
      (PortArm.Stack.word words y).Perm (b.X++b.Y) ∧ (b.X++b.Y).Nodup ∧ b.X≠[] ∧
      ParityNonzero.Only b.M b.X b.Y b.matching := by
  rw [h.wordsRead words]
  exact cards.verified h.circuit.phase.base.escrow h.circuit.phase.base.armed.ready meet (h.apart diff)

#print axioms paths
#print axioms classify
#print axioms commonRoot
#print axioms separate
end Tested
end PortClip
