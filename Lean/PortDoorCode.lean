import PortDoorRestore
import PortDoorMatch
import BoardChronicleSetDown
import PortDoorStaged
import PortSeedRoom
namespace PortDoorExec
open PortChart
open TensorBlocks (Table)
def tailCode (tb:Table) := ((restore tb ;;ₚ tileAssign) ;;ₚ beginWalk) ;;ₚ release
end PortDoorExec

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

open PortDoorExec (tailCode)
def doorCode (tb:Table):Nat→Program:=follow front.emit (follow (peeler tb) (tailCode tb).emit)

def tailFee (N rows legs:Nat):=
  ((477*N+77+(rows*(8*N+18)+1))+(16*N+18))+(4*N+7+(legs*(8*N+23)+1))

theorem actualBill (tb:Table) (ln:64≤PortBill.physical n)
    (l:i≤g) (q:j≤g) (d k:Nat):
    earlyFee (PortBill.physical n) d+k*PeelProbe.fee tb (width n)+tailFee (PortBill.physical n) i j≤
      bill tb n d g k:=by
  have a:=Nat.mul_le_mul_right (8*PortBill.physical n+18) l
  have b:=Nat.mul_le_mul_right (8*PortBill.physical n+23) q
  have e:=Nat.mul_le_mul_left g (show 8*PortBill.physical n+18≤10*PortBill.physical n by omega)
  have h:=Nat.mul_le_mul_left g (show 8*PortBill.physical n+23≤10*PortBill.physical n by omega)
  have r:=Nat.mul_le_mul_left d (show 68*PortBill.physical n+72≤70*PortBill.physical n by omega)
  unfold earlyFee findFee steps tailFee bill
  rw [Nat.mul_add (2048*PortBill.physical n),Nat.mul_add (128*PortBill.physical n),
    Nat.mul_one,Nat.mul_one,Nat.mul_comm (2048*PortBill.physical n) d,
    Nat.mul_comm (128*PortBill.physical n) g,Nat.mul_left_comm d 2048,Nat.mul_left_comm g 128]
  rw [Nat.mul_left_comm g 10] at e h
  rw [Nat.mul_left_comm d 70] at r
  omega

theorem Counted.postWall {x y:Ctrl F P} (p:Counted tb e₀ (N₀) (width u.n) (directory tb u.n) (C₀)
    (TQ) rows x y ticks) (i) (l:header tb≤i) (h:i<A₀):
    y.index i=x.index i:=p.fixed _ l (by omega)

#print axioms actualBill
#print axioms Counted.postWall
end PortChart.Exit.Doorway
