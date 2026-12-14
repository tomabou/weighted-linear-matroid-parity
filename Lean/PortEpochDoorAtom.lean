import PortEpochDoorChild
/-! Local scratch certification for pure index code. -/

namespace PortEpoch.Physical.Reader
open Lean.Grind ParityCode ParityPrice ParityMachine
open PortChart hiding physical
open PortBill (physical)
open PeelArray (Block)
open PortChart.Exit (Harvest)
open ParityBud (ends)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P}
  {i j k r N n A B T R g q p : Nat} {L M : List Nat}

open PortChart.Replay (hop)
open PortController (grand)
open ForestLine.Executable (Desk)
open PortEpoch.Physical.Sparse
open PortArm (slot owner pointer Directory)
variable {a : Desk F P}

open PortChart.Exit (Books)
variable {w : Books P} {S U V J : Nat} {lst ks : List Nat}

open PortGauge.Trim.Yard.Files (Home rootCell links)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortScanArena (Arena mark)
open PortRefresh (Plan)
open PortScrub (atStep atRun Step)
open StencilPort (header)
open PortFreshBank (Space)
open PortChart.Replay (Untouched)
open PortRoster (Roster)
open ParityPriceDigits (count)
variable {h : Harvest F P} {t : TensorBlocks.Table} {rr : Roster}
  {f past : Nat→Nat} {s : FiveStore.Store F} {routes : Nat→List Nat} {storage : Nat→Nat→List Nat}

open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files.Repair (Authority)
open PortGauge.Trim.Yard.Files (priceAt masks)
open PortGauge.Reroll (control)
open PortFreshBank (top)
open PortArm.Donor (Tagged)
open PortSeat (Locator Hooks)

open PortGauge.Trim.Yard.Files (zeroCell Saved)
open PortOwnerView (View)
open ForestLine.Executable (Frontline Book)
open PortChart.Exit (RoundInvariant)
namespace Bit
variable {old : Frontline F P} {d : Desk F P} {ds : Nat→Option Nat} {δ : Lex P}
open PortOwnerView (Floor layer atlas)
open PortChart.Exit.Reopen (Shell)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
variable {C Z : Nat}


def closedAt (a b : Nat) : Atom→Bool
  | .lit d _ | .mov d _ | .inc d | .dec d | .get d _ => decide (a≤d ∧ d<b)
  | _ => false

theorem qstep (d : Nat) (h : decide (A≤d ∧ d<B)=true) (x : Ctrl F P) (a : Nat) :
    Quiet x (setI x d a) A B := by
  have := _root_.of_decide_eq_true h
  exact ⟨rfl,rfl,rfl,fun i e=>set_ne _ _ (by omega)⟩

theorem qatom (sc : Scalars P) (x : Ctrl F P) (k : Atom) (e : closedAt A B k=true) :
    Quiet x (act sc x k) A B := by
  cases k <;> first | exact qstep _ e x _ | contradiction

theorem qblock (sc : Scalars P) (x : Ctrl F P) (aa : List Atom)
    (ok : aa.all (closedAt A B)=true) : Quiet x (after sc x aa) A B := by
  induction aa generalizing x with
  | nil => exact Quiet.refl _ _ _
  | cons k tail ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact (qatom sc x k ok.1).trans (ih (act sc x k) ok.2)

#print axioms qblock
end Bit
end PortEpoch.Physical.Reader
