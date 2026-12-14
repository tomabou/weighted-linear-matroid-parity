import PortCopyBridge
import PortCueControllerFee
/-! Split the price once between the two distinct stores of work.
The matching output is computed and paid twice on two different
rectangles. Zero new gates cost only a linear fixed setup. -/
namespace PortCopyWalk
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortLedger (Record Valid Local history Outside UniqueIn names absorbed expanded created)
open PortTrace (slots rankSlot Schedule Ticket reservations)
open PortBill (lines physical)
open PortPrefix (Book Extends size Certified spent diff)
open PortPivotBook (held)
open PortTwin (ops Output)
open PortBirth (Grow)
open ParityPeelPass (Gate)
open ParityInstall (Tags)
open FiveStore (Store eval)
open FiveStoreBudget (tick adds)
open TensorBlocks (Table)
set_option maxHeartbeats 1000000
set_option maxRecDepth 4200
set_option linter.unusedSectionVars false

variable {F P : Type} {u : Input F P} {t : Table} {x y : Ctrl F P}
    {N M A J E k i j n d g : Nat} {ps : List (Gate Nat)} {p : Gate Nat}
    {a : Tags Nat} {m : Nat→Nat} {s s₁ s₂ : Store F} {l : Nat}
    {v : Book F P} {z : Record}
open PortChart.Exit (Harvest Books)
open PortChart (Labels Runs Cmd queueBase extent positions)
open PortWalkPath (Prepared)
open PortRoster (Roster)
open PortPivot (Bid)
open PortLedger (cuts)
open ForestLine.Executable (Proposal Shelf)
open BoardCalendar (Log)
open ParityLayout (dr dc)
variable [Field F] [DecidableEq F] [IntModule P] [DecidableEq P] [LE P] [DecidableLE P]
  [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {r : Roster} {h : Harvest F P} {sc : Scalars P} {S : Labels}
  {b : Bid} {q : Log F P} {xs : List Nat}
open PortCopyRoster (replay Window)
open PortCopyLedger (assign book)
open PortTwin (Site Built)
open PortRawPath (Resident Cut)
open StencilClipSpec (agrees)
open RollKernel (Recipe)
open PortGauge.Deck (Saved)

variable {w : Ctrl F P} {c deg : Nat}

open PortGauge.Reroll (control)
open PortGauge.Deck (key)
open PortCopyContact (Ready log)
open PortRoster.Roles (Wide)
open PortRoster (bounds regions)
open PeelArray (Block)
variable {L : List Nat}

open PortChart (addr)
open PortController (step)
open PortDispatchLedger (body)
open PortRosterPath (Linked)
open PortReplayAt (place)
open PortPrefix (tab)
open PortResidual (tariff)
open PortBill (cost)
open StencilPivotQueue (Pairs)
open PortPivotSeries (store)
open PortRoster.Picks (selected)
variable {B : Recipe .rect (2*l) (4*l+1)}
    {ret reject resume : Nat} {front back pre more : Program} {pro : Cmd}
    {pairs : Pairs}

open PortChart.Exit (rack pivotPositions)
open PortChart.SlotReplay (view)
open PortSlotBijection (Disjoint slot)
open ParityPeelMixed (pad)
open PortRosterTransaction (charge)
open PortReplayRun (Spool)
open StencilPort (header)
open PortRawPath (Returned executeTracked)
variable {start : Ctrl F P}

open PortTwin.Seed (Arrival leadingPass)
open PortCopyLedger (book)
variable {Z : Ctrl F P} {fuel : Nat}

open PortDispatchLedger (kernel)
open PortFuel (prices)
open PortBill (rent)
open FiveBound (width)
open PhaseMachine (Bill)
open PortPeelAttach (add raise)
variable {R K : Nat} {bs : Bill}


def pivotPrice (t : Table) := 772+PortPeelSalary.minimum t
def spare (t : Table) := 2000+PortPeelSalary.minimum t
def minimum (B : Recipe .rect (2*l) (4*l+1)) :=
  PortTwin.minimum B+pivotPrice B.tab+spare B.tab

theorem retain (B : Recipe .rect (2*l) (4*l+1)) (hn : 0<n)
    (hc : minimum B≤c) (deg : Nat)
    (count : bs.factors=2*d ∧ bs.rebuilds=j) :
    PortCopyContact.fee B n d j+200*(d*physical n) ≤
      cost bs (tariff B c deg n)+16*physical n := by
  have enough : PortTwin.minimum B≤PortDispatchSteps.total B c := by
    unfold minimum at hc;unfold PortDispatchSteps.total;omega
  by_cases p : 0<d
  · have q:=PortTwin.pay B hn enough deg count p
    have m:=PortCopyRoster.price hn p
    unfold PortCopyContact.fee tariff kernel
    omega
  have eq : d=0:=by omega
  subst d
  have q:=PortTwin.funded B hn enough deg count
  have hp : 64≤physical n:=by unfold physical;omega
  unfold PortCopyContact.fee PortCopyRoster.fee PortTwin.fee PortGauge.Deck.steerFee tariff kernel
  simp only [Nat.zero_mul,Nat.zero_add] at q ⊢
  rw [Nat.mul_comm (physical n) 15]
  omega

theorem covered (B : Recipe .rect (2*l) (4*l+1)) (hc : minimum B≤c) (n deg : Nat)
    (bs : Bill) :
    cost bs (tariff B (pivotPrice B.tab) deg n)+
      spare B.tab*cost bs (rent n (kernel B n)) ≤ cost bs (tariff B c deg n) := by
  have h : PortDispatchSteps.total B (pivotPrice B.tab)+spare B.tab ≤PortDispatchSteps.total B c := by
    unfold minimum at hc;unfold PortDispatchSteps.total;omega
  have b:=raise h n deg (kernel B n) bs
  rw [add] at b
  refine Nat.le_trans (Nat.add_le_add (Nat.le_refl _) ?_) b
  rw [PortFuel.scale]
  exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))

theorem chargeFixed (t : Table) (hn : 0<n) (hp : 0<K) (hl : k≤K) (hi : k≤physical n)
    (limit : i+2*d≤physical n) :
    PortTwin.Seed.fee t n k d+427*((k+1)*physical n)+salary n i d+16*physical n ≤
      spare t*(K*(physical n*width n))+200*(d*physical n) := by
  have h:=PortTwin.Seed.fees t hn k d
  have less : max 1 k≤K:=by omega
  have wide:=FiveBound.width_pos hn
  have many:64≤physical n:=by unfold physical;omega
  have grow:=Nat.le_mul_of_pos_right (physical n) wide
  have ok:=Nat.le_mul_of_pos_left (physical n*width n) hp
  have old:=Nat.le_trans (PortPeelSalary.bounded t (by omega : 0<physical n) wide hi)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ less))
  have cap:=Nat.mul_le_mul (by omega : k+1≤2*K) grow
  rw [Nat.mul_assoc 2] at cap
  unfold salary fee PortGauge.Reroll.seekFee spare
  rw [Nat.add_mul 2000,Nat.mul_comm (physical n) 47]
  omega

#print axioms retain
#print axioms covered
#print axioms chargeFixed
end PortCopyWalk
