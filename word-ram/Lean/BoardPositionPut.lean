import BoardPositionSplit
import PortChartForcedFolios
/-! The forced latch is applied to the very re-headed book produced
by the arm relay, not a fresh live completion or a newly probed pair. -/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ForestLine.Executable BoardCalendar PortPivot BoardWalk ParitySenderTrack ParityGrowthFork ParityUnits
open Reopen.Gauge (Corresponds PositionFrame Docket)
open Reopen.Gauge.Mixed (Folios)
open Reopen.Gauge.Stack (extend)
open ForestLine.Executable.Desk (Response)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {s : Frontline F P} {w : Books P}
  {l z : Log F P} {δ : Lex P} {xs : Legs}
  {r p t d i j k : Nat} {pool : Nat→Roster} {mark : Nat→Option Nat} {kids : List Nat}
  {routes : Nat→List Nat} {c : Cutout}

namespace Pocket

theorem Split.indexed {a : Pocket F P} (cut : a.Split sc u w routes t d)
    (even : u.m%2=0) : a.Indexed sc u w routes := by
  obtain ⟨pre,r,p,xs,app,fork,out,v,both,_,cold,hot⟩ := cut.detail
  refine ⟨cut.toEntries,cut.safe,?_⟩
  cases spent : a.result.spent with
  | false =>
    obtain ⟨desk,bank,pages⟩ := cold spent
    rw [desk,bank,pages];exact v
  | true =>
    obtain ⟨trigger,stem,fr,desk,bank,pages⟩ := hot spent
    have done := (app.fold fork stem fr out trigger.1).1
    have dock : Docket (w.folder pre.desk (conduit r xs) t d) :=
      ⟨done.stock.cab.top,done.st.escrow.unique,done.st.escrow.own,done.st.escrow.due⟩
    rw [desk,bank,pages]
    exact v.forced app even trigger.1 fork fr dock

#print axioms Split.indexed
end Pocket
end PortChart.Exit

namespace PortChart.Exit.Station
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
  RebuildGeometry RebuildLive RebuildRetire RebuildBorder RebuildGraftDual
  RebuildMachine RebuildBorderShape RebuildRep BoardCalendar ParityBR ParitySenderCuts BoardWalk
open RebuildMove (bud tip)
open ForestLine (Touch)
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {s : Frontline F P} {w : Books P}
  {i j k g r e p t d : Nat} {l : Log F P} {a : Diary} {L : List Nat}
  (h : Station sc u s w) (mk : k∈w.cs) (pay : w.falling s.desk s.mark k = true)
local notation "D" => (bud h.board.w k)
local notation "T" => (tip h.board.w k)
local notation "A" => s.desk.s
local notation "Y" => (s.desk.s.entry D)
local notation "W" => (w.wires s.desk)
variable {key mate : Nat → Nat} {pool : Nat → Roster}
variable {δ : Lex P} {q : Tiles} {graph0 : ParityBR.Graph Nat} {xs : Legs}
  {children : Nat→Bool}
  (same : (l.tick δ).desk=s.desk)
  (u0 : Calibration l h.board k r g mk sc δ) (lay : Inside q graph0 h.board k g)
  (run : Thread (l.before h.board δ) h.board k g r mk sc δ q pool e p xs)
local notation "Z" => (l.openArm h.board k mk δ q pool r p xs)
local notation "B" => (s.desk.s.g.block D)
local notation "Tag" => (remarks l D s.mark q pool (occupied w k q.key))
local notation "K" => (dictionary s w k q pool)
local notation "Shaded" => (Desk.dim (Log.desk (l.openArm h.board k mk δ q pool r p xs)) (dictionary s w k q pool))


variable (top : Topology w) (even : u.m%2=0)
  (routes : Nat→List Nat)
  (canon : q.key=splitKey u w k)
  (c : Census h k q.key pool)


variable (family : Family h k l q pool)

variable (v : (l.openArm h.board k mk δ q pool r p xs).desk.Unsealed sc)
  {y : Nat}

variable (free : Free u s.desk s.mark)
  {line : Nat×Nat}
  (layout : pool=splitPool u w k routes)

local notation "Zed" => (Frontline.mk (Shaded) (Tag) (K))
variable (good : ParentReady h.board k)
  (faces : Faces q h.board.M pool) (wall : Cover h k q.key pool)
  (stock : SleepingStock s w)
  [Std.IsLinearOrder P] [OrderedAdd P]

open Reopen.Gauge (Corresponds PositionFrame Docket)
open Reopen.Gauge.Mixed (Folios)
open Reopen.Gauge.Stack (extend)
set_option maxHeartbeats 2700000
set_option maxRecDepth 7500
set_option linter.unusedSectionVars false
variable [LT P] [Std.LawfulOrderLT P] [DecidableEq P]
  (seq : Along q graph0 pool g e p xs) (rig : Rigid q graph0 h.board)
local notation "Out" => (Log.shade (Z) (K))
open ParityGrowthFork ParityUnits

variable (prior : Folios sc u s w routes) (both : Double s.desk.shelf w)
include h mk pay same u0 lay run even canon family free layout good faces wall stock seq rig prior both

theorem putSplit
    (names : Log.mustFold (Z).desk p r=true→l.FreePair t d) :
    (Pocket.put (Out) (Tag) (K) (forgetKey w k)
      (l.remaining h.board k mk q xs) xs r p t d routes).Split sc u (forgetKey w k) routes t d := by
  obtain ⟨app,tree,out,old,safe⟩ := h.reheaded mk pay same u0 lay run even routes canon family
    free layout good faces wall stock seq rig prior both
  refine Pocket.splitPut app tree out old safe ?_
  intro yes
  have pair := Thread.free (q:=q) (pool:=pool) (p:=p) (xs:=xs) (t:=t) (d:=d)
    u0.priced (names yes)
  rw [Log.tintOpen (b:=h.board) (m:=mk)] at pair
  exact pair

#print axioms putSplit
end PortChart.Exit.Station
