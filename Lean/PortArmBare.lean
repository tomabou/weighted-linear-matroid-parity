import PortArmForest
import PortChartMarks
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! In the initial (uncontracted) forest the outgoing word is a
singleton and each incoming letter is the owner gate recorded on tape.
In particular, here no abstract Diary or matching needs to be supplied
to the two-root decoder. -/
namespace PortArm
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortChart.Replay (Untouched jumped hop hopRun)
open StencilPort (header)
open TensorBlocks (Table)
open PortBill (physical)
open PortScanArena (mark dynamic Stays Arena)
set_option maxHeartbeats 920000
set_option maxRecDepth 5000
variable {F P : Type} {x y z : Ctrl F P} {u : Input F P} {tab : Table}
  {N A B T L D t b i j p q k R : Nat} {f : Nat→Nat} {g : Nat→Bool}

open ForestLine.Executable (Book Desk Cutout trim)
namespace Stack
variable {s : Book P} {z₀ z₁ xs ys : List Nat} {E H V J a c d e h r : Nat}

open ForestLine.Executable (Diary)
open PortChart.Exit (notes)
variable {v : Desk F P} {tag : Nat→Option Nat}

def bare (T : Nat) (x : Ctrl F P) : Diary :=
  ⟨fun i=>[x.index (x.index (slot T i)+2)],fun i=>[i]⟩

def direct (T : Nat) (x : Ctrl F P) := word (bare T x) x

theorem gateList (sd : Directory T N x v.s) (fit : ∀ j∈xs,j<N) :
    xs.flatMap (fun j=>(bare T x).I j++(bare T x).J j) =
      xs.flatMap (fun j=>(notes v tag (fun j=>[j])).I j++(notes v tag (fun j=>[j])).J j) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have small : i<N := fit _ List.mem_cons_self
    rw [List.flatMap_cons,List.flatMap_cons,ih (fun j h=>fit _ (List.mem_cons_of_mem _ h))]
    simp only [notes,bare,sd.slots.addr _ small,sd.links.gate _ (sd.slots.bounded _ small),
      Book.entry,ite_self]

theorem Cursor.directWord (c : Cursor T N x (rootPair v i j)) (dir : Directory T N x v.s)
    (tag : Nat→Option Nat) : direct T x=Stack.word (notes v tag (fun i=>[i])) x := by
  unfold direct Stack.word
  rw [c.decoded dir.slots]
  dsimp only
  rw [gateList (tag:=tag) dir c.left.fit,gateList (tag:=tag) dir c.right.fit]
  simp only [notes,bare,ite_self]

#print axioms Cursor.directWord
end Stack
end PortArm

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


open PortChart.Exit (notes Wards Cabinet)
open PortArm.Stack (direct)
namespace Tested
variable (h : Tested t u R d S v s x y r q xs archive sc A rs E f w z₀ i j)
include h

theorem bareRoots (meet : f.desk.meet=some (i,j)) (diff : y.index 18=0) (empty : w.cs=[]) :
    let L := direct (mark u.n R) y
    let b := w.patch f.desk L
    Basis (normalized u) u.rows b.B' ∧ defect b.B (graph u) = defect b.B' (graph u)+2 ∧
      L.Perm (b.X++b.Y) ∧ (b.X++b.Y).Nodup ∧ b.X≠[] ∧
      ParityNonzero.Only b.M b.X b.Y b.matching := by
  have p := h.circuit.phase
  have own : Directory (mark u.n R) (physical u.n) y f.desk.s := by
    rw [←h.circuit.session.desk];exact h.circuit.owners
  have words : Wards u f.desk f.mark w (fun i=>[i]) := Wards.atStart p.base.ports empty
  have c := words.cards p.base p.forward (Cabinet.empty empty)
  rw [h.cursor.directWord own f.mark]
  exact h.separate meet diff c

#print axioms bareRoots
end Tested
end PortClip
