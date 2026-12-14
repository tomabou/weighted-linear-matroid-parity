import PortEpochBirthPress
import PortEpochSelectBand

namespace PortEpoch.Later.Selection
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key read
open PortBill (physical)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Desk Shelf)
open PortLaunch.Records (ptr)
open PortRole (bank Words)
open PeelArray (Block)
open PortScanTariff (packet)
open PortZero
open PortStrips
open PortRefresh (Plan Prices Filled)
open PortOwnerView (AwakeView)
open PortPrefix (Book)
open PortRoster (Roster)
open FiveStore (Store eval)
open FiveBound (width)
open ParityGuard (Role covered)
set_option maxHeartbeats 2400000
set_option maxRecDepth 7200
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z v : Ctrl F P} {t : Table}
  {i j k n A B T R p X Y d₀ : Nat} {xs ys zs : List Nat} {a d : Desk F P}
  {V : Book F P} {s : Store F} {r : Roster} {ms ds : Nat→Option Nat}


open PortScanArena (Arena Protected mark)
open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files (priceAt rootCell)
open PortChart.Exit (Books)
open PortArm.Donor (Tagged)
open PortRefresh (queue heap)
open PortDeadlineMerge (key)
variable {num past : Nat→Nat} {w : Books P}

open PortController (step program join)
open PortSplitPC (chunk)
variable {full start p₀ : Program} {quiet pi pp cross lag : Nat} {c : Cmd} {d₁:Check}
open PortOwnerView (Cached Fence)
open PortLedger (Record)
open BoardCalendar (Sample Log)
variable {E:Record} {label:Nat→Nat} {pts:List (Sample F P)} {l:Log F P}
  {g:Awake t sc u V x} {W:Book F P}
open RollKernel (Recipe)
open PortTracked (body)
variable {K fuel deg extra reject ret final : Nat} {price:Cmd} {mid gap tail site piStart crossStart:Program}
  {a₀:Recipe .rect (2*K) (4*K+1)}
open PortChart.Exit.Chronicle (command)
open PortEpoch.Physical.Recut (routine routineFee observed Printed ordinaryRun)
open PortClockShift (pair)
open ForestLine.Executable (Frontline Cutout)
variable {D:Record} {label':Nat→Nat} {f:Frontline F P} {cut:Cutout} {s₁ s₂:Store F} {p₁ p₂:Nat}

open PortEpoch.Physical.Recut (ordinary pathFee toll)
open PortResidual (tariff)
open PortBill (cost)
open PortPrefix (size Extends diff spent)
variable {pre:Program} {g₀:Awake a₀.tab sc u V x}
/-- The only external parameters for this ordinary same-root fork are the
    literal command placement and the allowed global tariff.  In particular,
    no pending witness, prepared future survey, or free label is required. -/
theorem bandBirthAt (a:Recipe .rect (2*K) (4*K+1))
    (legal:u.Legal) (wide:128≤header a.tab)
    (cap:toll a 5329 ≤ PortDispatchSteps.total a fuel)
    (placed:PortReplayAt.Installed (body a price reject ret mid gap tail)
      (signedPress a) pre (addr start)) :
    BandBirth a sc u price reject ret mid gap tail site final fuel deg extra start (addr pre) wide:=by
  intro V x y lag i j E label pts l xs g _ fr b h _ hit same act win pc lead lim
  obtain ⟨k,ys,eq⟩:=stocked h.toSecure legal
  subst xs
  obtain ⟨z,j₀,W,h₁,E',tag,run,paid,secured,acc,ext,grows,born,basis⟩:=
    advancePress a b legal wide h.toSecure hit same act win cap deg lim
  obtain ⟨j₁,trace,steps⟩:=PortReplayAt.invoke placed pc run
  have f:=Frame.jump a.tab u h₁.R z (addr start)
  let h₂:=resume h₁ wide f
  have paired:PortOwnerView.Paired h₁.X.book:=by
    rw [born,(receiptBasis b act k).2]
    exact pairFolder h.pairing _ _ _
  have secure:=f.band (g:=h₁) wide legal (show Band h₁ E' tag _ _ ys from ⟨secured,paired⟩)
  exact .tick acc ext grows (join lead trace) (by omega) h₂.current
    (.enter h₂ secure rfl) h₂.pages basis

#print axioms bandBirthAt
end PortEpoch.Later.Selection
