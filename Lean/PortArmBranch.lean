import PortArmRoots
import PortSplitPC
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Actual two-exit dispatch in the host body.  The equal-root arm
continues directly at the next site, the unequal-root arm jumps to the
external augmentation continuation. Both targets are link constants. -/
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
variable {cross : Nat}

def rootNext (a : Recipe .rect (2*l) (4*l+1)) (price : Cmd) (left : Program) :=
  beginAt a price left+(roots a.tab).size+2

def rootCode (a : Recipe .rect (2*l) (4*l+1)) (price : Cmd) (left : Program) (cross : Nat) :=
  PortSplitPC.chunk (beginAt a price left) (roots a.tab) (.le 18 11) cross (rootNext a price left)

def rootSite (a : Recipe .rect (2*l) (4*l+1)) (price : Cmd) (left : Program) (cross : Nat)
    (right : Program) :=
  PortScanBoot.middle a price (left ++ rootCode a price left cross ++ right)

theorem onward (a : Recipe .rect (2*l) (4*l+1)) (price : Cmd) (left : Program) (cross : Nat) :
    rootNext a price left=beginAt a price (left ++ rootCode a price left cross) := by
  rw [rootNext,beginAt,beginAt,rootCode,PortSplitPC.chunk,List.length_append,
    List.length_append,Cmd.length]
  simp only [List.length_cons,List.length_nil]
  omega

theorem Circuit.branch (a : Recipe .rect (2*l) (4*l+1)) (price : Cmd)
    (reject ret cross : Nat) (left right gap tail : Program)
    (h : Circuit a.tab u R d S v s x r q xs archive sc A rs E f w z₀)
    (pc : x.pc=beginAt a price left) (win : (x.index 106,x.index 107)=(i,j))
    (hit : f.desk.meet=some (i,j)) :
    ∃ y m,Segment (PortController.step (body a price reject ret (rootSite a price left cross right) gap tail)
       sc u) x y m ∧ m≤rootsFee u.n+2 ∧
      Tested a.tab u R d S v s x y r q xs archive sc A rs E f w z₀ i j ∧
      y.pc=(if f.desk.ancestorAt i=f.desk.ancestorAt j then rootNext a price left else cross) := by
  obtain ⟨b,run,o⟩ := h.testRoots win hit
  let dest := if f.desk.ancestorAt i=f.desk.ancestorAt j then rootNext a price left else cross
  have check : test b (.le 18 11) ↔ f.desk.ancestorAt i≠f.desk.ancestorAt j := by
    rw [test,o.flag,o.cursor.zero]
    by_cases eq : f.desk.ancestorAt i=f.desk.ancestorAt j <;> simp [eq]
  obtain ⟨m,k,z⟩ := PortSplitPC.segment a price reject ret cross (rootNext a price left)
    left right gap tail (.le 18 11) run pc dest
    (fun v=>if_neg (check.mp v)) (fun v=>if_pos (Decidable.of_not_not (mt check.mpr v)))
  exact ⟨jump b dest,m,k,z,o.relocate dest,rfl⟩

#print axioms onward
#print axioms Circuit.branch
end PortClip
