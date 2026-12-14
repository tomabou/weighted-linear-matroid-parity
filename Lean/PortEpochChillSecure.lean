import PortEpochChillSeed
import PortEpochDeep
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
open Selection (Secure SecureRunning)
open PortController (step)
open FiveRoundsLedger (Family)
variable {full base start:Program} {f:Family}


def state (m:Initialized t u bid R h routes x) (ok:h.Restart sc u routes)
    (renew:PortChart.Exit.Compact.Renewed sc u h routes storage) :
    Awake t sc u (compactBlank u h routes) x where
  R:=R
  s:=FiveStore.initial (compact u h routes).desk.shelf.M
  r:=packed u h routes
  bid:=bid
  X:=slate sc u h routes storage
  d:=(compact u h routes).desk
  ds:=(compact u h routes).mark
  num:=PortGauge.Trim.Yard.Files.rank (goods u h)
  past:=(PortChart.Exit.Compact.cut (PortChart.Exit.reserve h.board)).get
  ready:=turn renew
  view:=Pre.view (dense ok) renew.ready.force ok.present.even
  file:=m.file
  signed:=m.signed
  loc:=m.locator
  locked:=m.locked
  strips:=m.board
  flags:=by
    change PortBatchArchive.Banks t u bid (initialLabels u (compact u h routes).desk.shelf.B) x
    rw [renew.exactB];exact m.banks
  old:=(Complete.initial _).1
  prior:=rfl
  mirror:=Mirror.next renew.ready

theorem resources (m:Initialized t u bid R h routes x) (ok:h.Restart sc u routes)
    (renew:PortChart.Exit.Compact.Renewed sc u h routes storage)
    (legal:u.Legal) (floor:control t u.n+17≤R)
    (pos:0<(state m ok renew).current.deficit)
    (a₀:Placement u (goods u h) f label) (valid:PortLedger.Forest (grand u) f) :
    Secure (state m ok renew) (PortChart.Exit.Chronicle.reset (grand u) f) label []
      (BoardCalendar.init (compact u h routes).desk)
      (fresh u (compact u h routes).desk) := by
  let g:=state m ok renew
  let E:=PortChart.Exit.Chronicle.reset (grand u) f
  have log:AwakeBooked g E label [] (BoardCalendar.init g.X.line.desk):=
    book g legal pos a₀ valid
  have packed:=dense ok
  obtain ⟨size,lim⟩:=packed.debit a₀
  have trueValid : PortLedger.Valid (lines u.m u.n) E:=by
    rw [←PortEpoch.dimension]
    exact log.active.hist.valid
  have stocked:=PortFreshLog.launch (compact u h routes).desk legal.1 legal.2.1 trueValid size
    m.file.plan.bound rfl
  have bound : (goods u h).cs.length≤(cuts f).length:=packed.bound a₀
  have h₀:=PortLedger.forest_bound valid
  have eq:=PortEpoch.dimension u
  have hi:=PortBill.dimensions legal.1 legal.2.1
  have cap:2*(goods u h).cs.length≤physical u.n:=by omega
  have nd:(goods u h).cs.Nodup:=by rw [packed.keys];exact List.nodup_range
  exact ⟨⟨⟨log,⟨m.file.plan.space,m.stored,stocked⟩,zero g,
    Slotted.start cap ((List.reverse_perm _).nodup_iff.mpr nd),(Complete.initial _).2,PortCue.ActiveClaims.empty,
    floor,m.empty,m.cold,lim⟩,m.cache⟩,m.deep⟩

#print axioms state
#print axioms resources
end PortEpoch.Later.Chill
