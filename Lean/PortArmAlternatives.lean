import PortArmBare
import PortArmAwaken
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! A finite decision theorem in the uncontracted forest. Nothing
in the input chooses between the fork and exchange alternatives.
The purse carried by the actual first priority debit satisfies the
empty-cut hypothesis for either value of its clock. -/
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


open PortArm.Stack (direct)
open ParityPrice (Lex)
variable {D : Job F P} {δ : Lex P} {prior : PortRosterBootPC.Ready t price D z}

theorem purse_empty (prior : PortRosterBootPC.Ready t price D z) (δ : Lex P) :
    (purse prior δ).cs=[] := by
  unfold purse
  split <;> rfl

def ExchangeAt (u : Input F P) (R : Nat) (y : Ctrl F P)
    (f : Frontline F P) (w : Books P) : Prop :=
  let L := direct (mark u.n R) y
  let b := w.patch f.desk L
  Basis (normalized u) u.rows b.B' ∧ defect b.B (graph u) = defect b.B' (graph u)+2 ∧
    L.Perm (b.X++b.Y) ∧ (b.X++b.Y).Nodup ∧ b.X≠[] ∧
    ParityNonzero.Only b.M b.X b.Y b.matching

theorem Tested.decide (h : Tested t u R d S v s x y r q xs archive sc A rs E f w z₀ i j)
    (meet : f.desk.meet=some (i,j)) (empty : w.cs=[]) :
    let b := h.circuit.session.armed.ready.live.family
    (y.index 18=1 ∧ root b i=root b j ∧ Fork b i j (readFork f.desk.s.g.block y)) ∨
    (y.index 18=0 ∧ root b i≠root b j ∧ ExchangeAt u R y f w) := by
  intro b
  obtain ⟨eq,ne⟩ := h.classify meet
  by_cases same : root b i=root b j
  · exact .inl ⟨eq.mpr same,same,h.commonRoot meet (eq.mpr same)⟩
  exact .inr ⟨ne.mpr same,same,h.bareRoots meet (ne.mpr same) empty⟩

theorem Circuit.alternatives (h : Circuit t u R d S v s x r q xs archive sc A rs E f w z₀)
    (pair : (x.index 106,x.index 107)=(i,j)) (meet : f.desk.meet=some (i,j)) (empty : w.cs=[]) :
    let b := h.session.armed.ready.live.family
    ∃ y,Runs sc u (roots t) x y (rootsFee u.n) ∧
      Tested t u R d S v s x y r q xs archive sc A rs E f w z₀ i j ∧
      ((y.index 18=1 ∧ root b i=root b j ∧ Fork b i j (readFork f.desk.s.g.block y)) ∨
       (y.index 18=0 ∧ root b i≠root b j ∧ ExchangeAt u R y f w)) := by
  obtain ⟨y,exec,p⟩ := h.testRoots pair meet
  exact ⟨y,exec,p,p.decide meet empty⟩

#print axioms purse_empty
#print axioms Tested.decide
#print axioms Circuit.alternatives
end PortClip
