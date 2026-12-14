import PortEpochChillSecure
import PortEpochSelectBand
namespace PortEpoch.Later.Chill
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key read
open PortBill (physical)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Desk Shelf Frontline)
open PortOwnerView (AwakeView)
open PortPrefix (Book)
open PortRoster (Roster)
open FiveStore (Store eval)
open FiveBound (width)
open PortScanArena (Arena)
open PortGauge.Trim.Yard (vault Fenced allocate)
open PortChart.Exit (Books Harvest Mirror reserve graph)
open PortChart.Exit.Compact (capacity Indexed accounts)
open PortChart.Exit.RoundState.Rotor (Sheet Ready)
open PortController (grand span)
open PortSeat (Restocked compact goods packed)
open PortLedger (Record cuts)
open BoardCalendar (Sample Log)
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z v : Ctrl F P} {t : Table}
  {i j k n A B T R : Nat} {xs ys zs : List Nat} {a d : Desk F P}
  {V W : Book F P} {s : Store F} {r : Roster} {ms ds : Nat→Option Nat}
  {num past : Nat→Nat} {w : Books P}
  {E:Record} {label:Nat→Nat} {pts:List (Sample F P)} {l:Log F P}
  {g:Awake t sc u V x} {bid:PortPivot.Bid} {h:Harvest F P}
  {routes:Nat→List Nat} {storage:Nat→Nat→List Nat}
  {b:Shelf F} {sheet:Sheet F P}
open PortFreshBank (Space Stored top before)
open PortGauge.Reroll (control)
open PortEpoch.Physical.Reader.Clean (stripe)
open PortScanArena (mark limit)
open PortChart (archive extent positions queueBase flags)
open PortRole (bank)
open PortGauge.Trim.Yard (facts under)
open PortGauge.Trim.Yard.Files (rootCell mirror priceAt)
open PortGauge.Trim.Yard.Files.Repair (charged)
open PortArm.Donor (Tagged)
open PortRefresh (Plan)
open PortSeat (Locked Locator handle depot table)
open PortChart.Exit.Reopen (bud)
open PortFreshPairs (queue)
open PortBill (lines)
open PortBufferStart (blank)

open PortOwnerView (Cached)
open PortChart.Exit.Reopen (Shell)
open PortChart.Exit.Compact (routed)
open PortStrips.Restart (rebuild rebuildRun)
open PortSeat (files)
open PortEpoch.Physical.Reader.Clean (Available)
variable {p:PortGauge.Trim.Region}

open PortChart.Exit.Chronicle (carried Placement)
open PortGauge.Trim.Yard.Files.Repair.Rise (Slotted)
open PortChart.Exit.Sweeper (Complete)
open Selection (Band BandRunning)
open PortController (step)
open FiveRoundsLedger (Family)
variable {full base start:Program} {f:Family}


theorem bandOpening (legal:u.Legal) (wide:128≤header t)
    (site:PortReplayAt.Installed full (activate t) base (addr start))
    (c:Archive t sc u x) (cargo:Cargo c)
    (e:Restocked sc t u c.bid c.base c.event (allocate t u c.base c.event.board)
      c.path storage x y)
    (pc:y.pc=addr base) (busy:2≤c.deficit) (carry:carried u c.event.ledger) :
    ∃z j,Segment (step full sc u) y z j ∧ j≤5000*mass u.n ∧
      ∃s:Survey t sc u (compactBlank u c.event c.path) z,BandRunning t sc u start s ∧ Installed c s:=by
  obtain ⟨z,run,q⟩:=activateRun sc legal wide cargo.region c.restart e
  obtain ⟨j,seg,le⟩:=PortReplayAt.invoke site pc run
  obtain ⟨f,label,orig,forest⟩:=carry.restart c.restart
  let g:=state q c.restart (readRenewal e)
  have debt:g.current.deficit=c.deficit:=
    Nat.add_right_cancel ((readRenewal e).drop.symm.trans c.restart.drop)
  have pos:0<g.current.deficit:=by omega
  have valid:=resources q c.restart (readRenewal e) legal cargo.region.low pos orig forest
  have m:=Selection.Frame.jump t u g.R z (addr start)
  have pair:PortOwnerView.Paired g.X.book:=
    (PortOwnerView.dense (PortChart.Exit.Compact.Indexed.station c.restart.present.base
      c.restart.present.even) c.restart.present.even).paired
  have final:=m.band (g:=g) wide legal ⟨valid,pair⟩
  have fee₀:=budget (Nat.lt_of_lt_of_le legal.1 legal.2.1)
  exact ⟨_,j,seg,by omega,_,.enter (Selection.resume g wide m) final rfl,⟨rfl,rfl,rfl,rfl⟩⟩

#print axioms bandOpening
end PortEpoch.Later.Chill

