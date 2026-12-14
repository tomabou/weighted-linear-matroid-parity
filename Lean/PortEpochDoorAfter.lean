import PortEpochDoorPage
import PortEpochDoorErase
import PortOwnerAdvance
/-! A released word can be decoded immediately AFTER the real cap
advance, using the winner pointer which is available in that state.
The falling sender and its gate move oppositely; their sum does not
change. A physical owner renaming also leaves this sum unchanged. -/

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

structure Charged (u : Input F P) (a : Desk F P) (i : Nat) : Prop where
  point : i∈a.shelf.axes
  here : a.s.entry i∈a.shelf.axes
  budget : 2*grand u≤physical u.n

theorem charged (a : RoundInvariant sc u old w routes storage) (m : k∈w.cs)
    (pay : w.falling old.desk old.mark k=true) (legal : 0<u.m ∧ u.m≤u.n)
    (v : View old.desk d old.mark ds) :
    Charged u (d.bump δ) (w.stalk k) ∧
      amount (d.bump δ) (w.stalk k)=amount old.desk (w.stalk k) := by
  let i:=w.stalk k
  have h:=a.mounted.st
  have live:=h.armed.ready.live
  have plus : old.desk.s.g.role i=.plus:=(h.flag m pay).2
  have prev:= (h.returning m pay).1
  have sender:=live.live plus
  have enter:=live.book.entrance plus prev
  have gate:=live.bound _ enter.1
  have zero:=live.notIdle enter.1
  have neq := (live.book.parent _ _ plus prev).2.2.1
  have minus : old.desk.s.g.role (old.desk.s.entry i) = .minus := by
    unfold Book.entry
    cases e:old.desk.s.g.role (old.desk.s.gate (old.desk.s.g.block i)) <;> grind only
  have port : d.s.entry i=old.desk.s.entry i:=v.gate _ sender
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · change i∈d.shelf.axes
    rw [v.shelf];exact sender
  · change d.s.entry i∈d.shelf.axes
    rw [v.shelf,port];exact gate
  · change 0<u.m ∧ u.m≤2*u.g at legal
    have equal : u.n=2*u.g:=rfl
    have eqc : count u=u.g+u.m/2:=rfl
    unfold grand physical
    omega
  change amount (d.bump δ) i=amount old.desk i
  unfold amount;dsimp only
  have pair : (d.bump δ).s.g.h i+(d.bump δ).s.g.h ((d.bump δ).s.entry i)=
      old.desk.s.g.h i+old.desk.s.g.h (old.desk.s.entry i):=by
    change (d.bump δ).s.g.h i+(d.bump δ).s.g.h (d.s.entry i)=_
    rw [port]
    simp only [Desk.bump,Book.bump,ParityGuard.advance,v.height,v.roles,plus,minus,ParityGuard.move]
    grind only
  have same:=congrArg Lex.aux pair
  change ((d.bump δ).s.g.h i).aux+((d.bump δ).s.g.h ((d.bump δ).s.entry i)).aux=
    (old.desk.s.g.h i).aux+(old.desk.s.g.h (old.desk.s.entry i)).aux at same
  rw [same]

#print axioms charged
end Bit
end PortEpoch.Physical.Reader
