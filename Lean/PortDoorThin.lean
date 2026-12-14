import PortDoorWall
import BoardChronicleSetDown
import PortSeedRoom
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
open PortDoorExec (Stored)
open PortController (step program)
variable {ticks : List Ticket} {full:Program} {n:Nat}

theorem Front.ready (z:grid) (p:Front x y (A₀) (N₀) (TQ) (r₀) (mark u.n R)
      s.desk.shelf rows cols) :
    Live tb u e₀ y ∧ PortPeelABI.Input tb (N₀) (directory tb u.n) (C₀) rows cols (tape y):=by
  have lim:=attic z
  have plan:=z.ready.plan
  have d₁:=zone plan
  have low:=d₁.floor
  have lo:=d₁.lo
  have roomy:=d₁.room
  have start:=d₁.ceiling
  have hi:=d₁.start
  have near:=d₁.roster
  have q:=d₁.pool
  have wide:=z.ready.bank.space.upper
  have enough:=z.ready.bank.space.nonzero
  have pr:Protected tb u R x y:=
    ⟨fun i l _ h=>p.same i (by omega) (by omega),fun i _=>congrFun p.field i,
      fun i l _=>p.val i (by omega),p.res⟩
  refine ⟨pr.buffer plan.arena z.ready.live,?_,?_,p.data.first,p.data.next,p.data.last,p.data.rows,p.data.cols⟩
  · exact Nat.le_trans (PortTwin.Seed.floor tb u) (show P₀≤C₀ by omega)
  change C₀+2*N₀≤y.index (header tb+1)
  rw[p.same _ (by omega) (by omega)]
  exact Nat.le_trans (by omega) plan.arena.safe

theorem Front.toWall (w₀:49≤header tb) (p:Front x y A N q r E s.desk.shelf rows cols):
    Wall tb A x y:=
  ⟨fun _ l b=>p.same _ (by omega) (by omega),fun i l=>p.val i (by omega),fun i _=>congrFun p.field i,p.res⟩

theorem Front.barrier (z:grid) (p:Front x y (A₀) (N₀) (TQ) (r₀) (mark u.n R) s.desk.shelf rows cols)
    (me:Counted tb e₀ (N₀) (width u.n) (directory tb u.n) (C₀) (TQ) rows y v ticks):
    Wall tb (A₀) x v:=
  (p.toWall (zone z.ready.plan).floor).trans ⟨fun _ l m=>me.fixed _ l (by omega),
    fun i _=>congrFun me.value i,me.field,me.result⟩

include c
theorem Sites.thin (z:grid) (p:Front x y (A₀) (N₀) (TQ) (r₀) (mark u.n R) s.desk.shelf rows cols)
    (site:SetDown (peeler tb) full n)
    (actual:Sweeper.Match s.desk e₀) (size:s.desk.shelf.axes.length≤32*u.n):
    ∃ v j,∃ts:List Ticket,Segment (step full sc u) (jump y n) v j ∧
      v.pc=n+(peeler tb n).length ∧ j≤ts.length*PeelProbe.fee tb (width u.n) ∧
      Counted tb e₀ (N₀) (width u.n) (directory tb u.n) (C₀) (TQ) rows y v ts:=by
  obtain ⟨pre,post,pc,eq⟩:=site.raw
  obtain ⟨buf,data⟩:=p.ready z
  have cap:N₀≤64*width u.n*width u.n:=by
    unfold PortBill.physical
    rw[Nat.mul_assoc,←Nat.pow_two]
    exact Nat.mul_le_mul_left _ (FiveBound.width_cover _)
  have positive:0<u.n:=by have :=z.ready.bank.space.nonzero;unfold PortBill.physical at this;omega
  obtain ⟨v,j,ts,body,endAt,quote,m⟩:=peelThin (x:=y) pre post buf cap data
      c.door c.lay rfl rfl rfl p.panel actual size positive (boundGrid z)
  refine ⟨_,_,_,?_,?_,quote,m⟩
  · rw [PortController.step,eq,pc]
    exact body
  rw [endAt,pc,peeler,PeelMachine.length]

#print axioms Front.ready
#print axioms Front.toWall
#print axioms Front.barrier
#print axioms Sites.thin
end PortChart.Exit.Doorway
