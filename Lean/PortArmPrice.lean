import PortArmPay
import PortPulseClip
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Both types of paid clip are individual native transitions. A
source-only, zero-owner case has no positive debit and is deliberately
reported as an ordinary linear segment, to be joined to the scan. -/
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

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] [DecidableEq P]
    [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem composite (v : PortPrefix.Book F P) (o : FiveStore.Op F) (ds : List Nat) (b j : Nat) :
    Extends v (retired (append v o b) ds j) ∧ size v<size (retired (append v o b) ds j) := by
  have initial := (grows v o b).2
  have len := (PortPulseRetire.growth (append v o b) ds j).2
  refine ⟨⟨rfl,⟨o::PortPulseRetire.ops F ds,?_⟩,List.prefix_refl _,List.prefix_refl _,
    List.prefix_refl _⟩,by omega⟩
  simp only [append,retired,List.append_assoc,List.cons_append,List.nil_append]

omit [DecidableLE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem Settled.returned (h : Settled t u R d S v s x y r q k ys z₁ sc A rs E f i j)
    (done : Nat) : Settled t u R d S v s x (jump y done) r q k ys z₁ sc A rs E f i j := by
  obtain ⟨mid,after⟩ := h.done
  have a := h.frame.arena
  exact ⟨⟨mid,after.returned done⟩,⟨⟨a.above,a.safe,a.first,a.last⟩,h.frame.base,h.frame.fixed⟩,
    h.owners.copy (fun _ _ _=>rfl),h.tags,h.complete,h.value,h.result⟩

omit [LT P] [DecidableEq P] [Std.LawfulOrderLT P] in
theorem sourceCredit (a : Recipe .rect (2*l) (4*l+1)) (hn : 0<u.n)
    (hc : PortArmPay.minimum a≤c) (deg : Nat) (ne : ds≠[])
    {bill : PhaseMachine.Bill} (mode : PortRankLedger.Billed u.n v (retired v ds γ) bill) :
    whole a u.n ds.length (sourceFee u.n) γ+1≤PortBill.cost bill (PortResidual.tariff a c deg u.n) := by
  have paid := PortArmPay.source a hn hc deg mode
  have part := PortPulseRetire.costPart (PortPulseRetire.due mode) u.n
    (StencilRepeat.fee a (physical u.n)) c deg
  have le : 2400≤c := by unfold PortArmPay.minimum at hc;omega
  have room := Nat.le_mul_of_pos_right (physical u.n) (FiveBound.width_pos hn)
  have span := Nat.le_mul_of_pos_left (physical u.n*width u.n) (show 0<2*ds.length by
    have := List.length_pos_iff.mpr ne;omega)
  have balance : 2400*physical u.n≤PortBill.cost bill
      (PortFuel.prices u.n c deg (StencilRepeat.fee a (physical u.n))) :=
    Nat.le_trans (Nat.mul_le_mul le (by omega)) part
  rw [PortResidual.tariff,PortDispatchSteps.split]
  unfold PortDispatchLedger.kernel
  omega

#print axioms composite
#print axioms Settled.returned
#print axioms sourceCredit
end PortClip
