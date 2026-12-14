import PortDoorRecall
import PortDoorStock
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

open PortDoorExec (tailCode matchStable)
include c
theorem Sites.railSize (z:grid): ∀i∈(TQ).ports,i<N₀:=by
  have live:=(slice a.toRoundInvariant c.mem c.pay).axis
  exact fun i m=>boundGrid z _ (live (Tiles.listed.mp m).1)

theorem Sites.loadRail (z:grid) (p:PRE₀) (m:PEEL₀)
    (h:Arrived tb v b (A₀) (N₀) (TQ) (r₀) (mark u.n R) rows)
    (actual:Sweeper.Match s.desk e₀):
    ∃y₁,Runs sc u tileAssign b y₁ (rows.length*(8*N₀+18)+1) ∧
      Keep b y₁ 10 29 (A₀+5*N₀) (A₀+6*N₀) ∧ Stock y₁ (A₀) (N₀) (TQ) (r₀) (mark u.n R):=by
  have n:=z.ready.bank.space.nonzero
  have hi:=z.ready.bank.space.upper
  have g:=h.moved
  have first:=g.beginAt.trans m.start
  have last:=g.endAt.trans m.stop
  have only:=clipped c.door c.lay rfl rfl rfl p.panel actual
  have bound:∀i∈rows++cols,i<N₀:=fun i m=>c.railSize z _ ((p.panel.exact _).mp m).1
  obtain ⟨pts,perm,data⟩:=h.ready
  obtain ⟨v₁,r,f,hold,linked⟩:=matchStable sc u first
    (show b.index 27=C₀+3*rows.length+2*rows.length by omega)
    g.mate (by omega) (by omega) data perm p.panel.nd bound only.1
  rw [show A₀+5*N₀+N₀=A₀+6*N₀ by omega] at f
  exact ⟨v₁,r,f,toStock n (by omega) f g.size g.base hold h.stored h.paint
    (fun i m d=>linked i ((p.panel.exact _).mpr ⟨m,d⟩))⟩

theorem Sites.play (z:grid) (p:PRE₀) (m:PEEL₀) (actual:Sweeper.Match s.desk e₀):
    ∃z₁,Runs sc u (tailCode tb) v z₁ (tailFee (N₀) rows.length (TQ).run.length) ∧
      Keep v z₁ 10 42 (A₀) (A₀+18*N₀) ∧ z₁.index 42=mark u.n R ∧
      Stated z₁ (A₀) (r₀) (TQ).g (TQ).t ((TQ).mate (TQ).t) (TQ).run:=by
  obtain ⟨b₁,r₁,o⟩:=recall z p m
  obtain ⟨b₂,r₂,p₂,h⟩:=c.loadRail z p m o actual
  have len:=Nat.le_trans c.lay.route.2.2 (cardBound z c)
  obtain ⟨y₁,b₃,r₃,r₄,p₃,l,w₁⟩:=h.finish sc u c.lay (c.railSize z) len
  have early:Keep v b₁ 10 42 (A₀) (A₀+18*N₀):=
    ⟨fun _ l _=>o.moved.same _ (by omega),o.moved.field,o.moved.val,o.moved.res⟩
  exact ⟨_,((r₁.seq r₂).seq r₃).seq r₄,
    (early.trans (p₂.span (by omega) (by omega) (by omega) (by omega))).trans
      (p₃.span (by omega) (by omega) (by omega) (by omega)),l,w₁⟩

#print axioms Sites.railSize
#print axioms Sites.loadRail
#print axioms Sites.play
end PortChart.Exit.Doorway
