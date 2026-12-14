import PortEpochSelectCache
import PortEpochAwakeMeet
/-! A different-root hit invokes the paid archive reader on this very
state and the joint replay transaction. No dormant-zero condition. -/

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
open PortEpoch.Physical.Reader.Clean.Dawn (terminal)

theorem crossAt (g:Awake a₀.tab sc u V x)
    (p : Owned g E label pts l xs)
    (legal:u.Legal) (wide:128≤header a₀.tab)
    (bound : margin a₀.tab+(StencilPivotBuild.price a₀.tab+7000)≤extra)
    (installed:PortReplayAt.Installed (body a₀ price reject ret mid gap tail)
         (terminal a₀.tab) crossStart (addr (transaction a₀ price reject ret mid gap site final)))
    (lead:Segment (step (body a₀ price reject ret mid gap tail) sc u) x y lag)
    (fee₀:lag≤fee a₀.tab u.n) (fr:Frame a₀.tab u g.R x y)
    (hit:g.X.line.desk.meet=some (i,j))
    (diff:g.X.line.desk.ancestorAt i≠g.X.line.desk.ancestorAt j)
    (pair:PortClockShift.pair y=(i,j)) (pc:y.pc=addr crossStart) :
    FreshMove a₀ price reject ret mid gap tail true site final fuel deg extra
      (Running a₀.tab sc u start) g.current := by
  let b:=resume g wide fr
  have own:Owned b E label pts l xs:=fr.owned wide legal p
  have ticket:=own.toResources.ticket legal hit diff pair
  exact ticket.meet g.current b rfl rfl rfl rfl rfl wide installed pc lead
    (Nat.le_trans fee₀ (once a₀.tab g.strips.pos)) bound

#print axioms crossAt
end PortEpoch.Later.Selection
