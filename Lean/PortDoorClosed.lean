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

theorem Stocked (z:grid) (p:PRE₀) (m:PEEL₀) (keep:Keep v b 10 42 (A₀) (A₀+18*N₀))
    (loc:b.index 42=mark u.n R)
    (text:Stated b (A₀) (r₀) (TQ).g (TQ).t ((TQ).mate (TQ).t) (TQ).run)
    (len:(TQ).run.length≤N₀) (final : Nat):
    Staged tb u R x (jump b final) e₀ rr s w routes storage d ds f past δ k ticks:=by
  have from₀:=p.barrier z m
  have ok:=from₀.restored z m.buffer
  have attic₀:=attic z
  have floor:=(zone z.ready.plan).floor
  have n:=z.ready.bank.space.nonzero
  have hi:=z.ready.bank.space.upper
  have small:=(zone z.ready.plan).start
  have row:=(zone z.ready.plan).roster
  have ctr:=(zone z.ready.plan).pool
  have large:=(zone z.ready.plan).large
  have pr:Protected tb u R v (jump b final):=
    ⟨fun _ l _ h=>keep.same _ (by omega) (by omega),fun i _=>congrFun keep.field i,
      fun i _ _=>congrFun keep.val i,keep.res⟩
  have done:MOVE₀ x (jump b final):=from₀.trans
    ⟨fun i low low₁=>keep.same i (by omega) (by omega),
      fun i _=>congrFun keep.val i,fun i _=>congrFun keep.field i,keep.res⟩
  have valid:=done.restored z (pr.buffer ok.plan.arena m.buffer)
  refine ⟨⟨y,v,rows,m⟩,valid,?_,?_,?_,len,loc,valid.plan.size,done.same,done.val,done.field,done.res⟩
  · intro i l
    have h:=z.deep i l
    unfold PortDeadlineMerge.key PortLaunch.Records.ptr PortDeep.base at h ⊢
    rw [done.val _ (by omega),done.val _ (by omega),h]
  · intro i l
    have h:=z.signed i l
    unfold PortDeadlineMerge.key PortLaunch.Records.ptr PortShadow.base at h ⊢
    rw [done.val _ (by omega),done.val _ (by omega),h]
  exact ⟨text.left,text.right,text.stem,text.gate,text.tip,text.mate,text.source⟩

#print axioms Stocked
end PortChart.Exit.Doorway
