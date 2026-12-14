import PortDoorThin
import PortDoorCode
namespace PortChart.Exit.Doorway
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
  RebuildGeometry RebuildLive RebuildRetire RebuildBorder RebuildGraftDual
  RebuildMachine BoardCalendar ParityBR ParitySenderCuts
open RebuildMove (bud tip)
open ForestLine (Touch)
open ParityNonzero BoardWalk Station
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [Std.IsLinearOrder P] [OrderedAdd P]
    {sc : Scalars P} {u : Input F P} {s : Frontline F P} {w : Books P}
    {i j k l g t r e N : Nat} {L rows cols : List Nat} {h : Station sc u s w}
    {q : Tiles} {G : Graph Nat}
open PortEpoch.Physical.Sparse (requestDoor lookup)
open PortController (grand)
open Reopen.Gauge.Heritage (Child)
open Chronicle (tileRequest)
open Reopen (H cabin)
variable [DecidableEq P] [LT P] [Std.LawfulOrderLT P]
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {δ : Lex P}
  {a : RoundState sc u s w routes storage} {l₀ : Log F P} {p₀ : Pocket F P}
  {u₀ d₀ : Nat}
local notation "TQ" => tileRequest u s w routes storage k
local notation "L₀" => requestDoor s w storage k
local notation "D₀" => w.stalk k
local notation "Y" => s.desk.s.entry (D₀)
local notation "T" => w.tip k
open PortEpoch.Physical.Sparse (raw_iff)
open PortOwnerView (Reveal)
open Reopen (cabin_iff)
variable (c : Sites a k)
local notation "J" => (grand u+j)
local notation "W" => (w.tick s.desk s.mark δ)
local notation "N₀" => (PortBill.physical u.n)
local notation "sub" => (List.filter (w.sets j) (L₀))
local notation "pt" => Tiles.port (TQ) (J)

open PortEpoch.Physical.Reader.Bit (Mask visible)
open PortController (fullLabels totalColumns)
variable {x : Ctrl F P} {B C : Nat}

open PortDoorExec (Fade Soft fixed rodRun attachRun joinRun attach join)
open ParityMachine ParityRectRun PortChart
variable {M S U D A I G R E Z : Nat} {y z : Ctrl F P} {js : List Nat}

open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files (priceAt slots masks)
open PortEpoch.Physical.Door (Tableau)
open PortEpoch.Physical.Reader.Bit (ownerRow)
open TensorBlocks (Table)
variable {tb:Table} {e₀:FiveStore.Store F} {rr:PortRoster.Roster}
  {d:Desk F P} {ds:Nat→Option Nat} {f past:Nat→Nat} {ask:Nat→Bool}
local notation "grid" => Tableau tb u R x e₀ rr s w routes storage d ds f past δ k ask
local notation "V₀" => vault u.n R
local notation "P₀" => queueBase tb u
local notation "A₀" => (V₀+8*(N₀*N₀))
local notation "F₀" => (A₀+4*N₀)
local notation "G₀" => PortSeat.handle u.n R
local notation "U₁" => (V₀+8*N₀)
local notation "D₁" => PortShadow.base u.n R
local notation "kids" => w.cs.reverse.filter ask

open PortScanArena (mark Arena Protected limit)
open PortEpoch.Physical.Reader (Valid zone)
open PortClip (Live)
open PortGauge.Trim.Yard.Files (links mirror rootCell)
open PortGauge.Trim.Yard.Files.Repair (Authority)
open StencilPort (header)
open StencilStartup (directory)
open FiveBound (width)
open PortDoorExec (SliceFrame)
local notation "C₀" => (A₀+12*N₀)
local notation "B₀" => (A₀+6*N₀)
local notation "r₀" => Station.father s.desk (D₀)
local notation "Q₀" => Valid tb u R
variable {v b:Ctrl F P}

open PortEpoch.Physical.Door (Ticket)
open PortEpoch.Later.Selection (SetDown follow)
open PortEpoch.Physical
open PortOwnerView.Arm (Stated)
open PortDoorExec (Stored Rail Raw restore restoreRun tileAssign matchingRun beginWalk beginRun release releaseRun)
open PortController (step program)
variable {ticks : List Ticket} {full:Program} {n:Nat}

open PortArm.Stack (Keep)
open PortDoorExec (More)
local notation "MOVE₀" => Wall tb (A₀)
local notation "PRE₀" => Front x y (A₀) (N₀) (TQ) (r₀) (mark u.n R) s.desk.shelf rows cols
local notation "PEEL₀" => Counted tb e₀ (N₀) (width u.n) (directory tb u.n) (C₀) (TQ) rows y v ticks

theorem cardBound (z:grid) (c:Sites a k): (TQ).units.length≤N₀:=by
  have live:=(slice a.toRoundInvariant c.mem c.pay).axis
  have lim:(TQ).cells⊆List.range (N₀):=fun i m=>List.mem_range.mpr (boundGrid z i (live m))
  have small:=(ParityDefect.subset_bound c.lay.nd lim)
  rw[List.length_range] at small
  apply Nat.le_trans _ small
  simp only[Chronicle.tileRequest,bookTiles,boxes,List.length_map]
  exact List.length_filter_le _ _

structure Arrived (tb:Table) (v b:Ctrl F P) (A N:Nat) (q:Tiles)
    (r E:Nat) (rows:List Nat):Prop where
  moved:More v b A N
  stored:Stored b (A+6*N) r q.g q.t E
  paint:Paint q N (fun i=>b.index (A+4*N+i))
  ready:∃pts:StencilPivotQueue.Pairs,pts.Perm (rows.map (fun i=>(i,q.mate i))) ∧
    StencilPivotQueue.words (tape b) (A+12*N+3*rows.length) pts

theorem recall (z:grid) (p:PRE₀) (m:PEEL₀):
    ∃b,Runs sc u (restore tb) v b (477*N₀+77) ∧
    Arrived tb v b (A₀) (N₀) (TQ) (r₀) (mark u.n R) rows:=by
  have o:=p.barrier z m
  have ok:=o.restored z m.buffer
  have low:=(zone z.ready.plan).floor
  have l:=(zone z.ready.plan).lo
  have r:=(zone z.ready.plan).room
  have st:=(zone z.ready.plan).start
  have ro:=(zone z.ready.plan).roster
  have up:=(zone z.ready.plan).pool
  have hi:=ok.bank.space.upper
  have n:=ok.bank.space.nonzero
  have door:v.index (PortOwnerView.index R (N₀)+1)=A₀:=
    (o.same _ (by unfold PortOwnerView.index;omega)
      (by unfold PortOwnerView.index;omega)).trans z.door
  obtain ⟨b,run,a₀⟩:=restoreRun sc ok.plan.arena ok.plan.space ok.plan.size door
  have old (i) (lo:A₀≤i) (high:i<C₀):b.index i=y.index i:=
    (a₀.same _ (by omega)).trans (m.fixed _ (by omega) (by omega))
  obtain ⟨pts,perm,data⟩:=m.pairs
  refine ⟨_,run,a₀,⟨?_,?_,?_,?_⟩,
    p.paint.same (fun _ m=>old _ (by omega) (by omega)),pts,perm,
    StencilPivotQueue.copy data (fun _ l _=>a₀.same _ (by omega))⟩
  · exact (old _ (by omega) (by omega)).trans p.backup.parent
  · exact (old _ (by omega) (by omega)).trans p.backup.gate
  · exact (old _ (by omega) (by omega)).trans p.backup.tip
  exact (old _ (by omega) (by omega)).trans p.backup.root

#print axioms cardBound
#print axioms recall
end PortChart.Exit.Doorway
