import BoardPositionClip
import PortChartSignedFolios

/-! The normalized signed dictionary is transported across the actual
cascading reattachment of the exposed arms. This also proves the updated
real-owner directory against the new numeric block map, not only
equivalence of the old partition. -/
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

include h mk same

theorem correspondsAfter (p0 : Corresponds u s.desk) :
    Corresponds u (Shaded) := by
  have info := h.stableSigns (q:=q) (xs:=xs) (pool:=pool) (p:=p) (r:=r) mk same
  have basis := h.originFields (q:=q) (xs:=xs) (pool:=pool) (p:=p) (r:=r) mk same
  refine ⟨info.2.1.trans p0.labels,?_,?_⟩
  · exact info.2.2.trans (p0.sign.trans (congrArg ForestLine.coeff basis.1.symm))
  intro i mi
  change (Z).desk.s.owner i=(Z).desk.s.g.block (2*i)
  have jt := Thread.table (s:=l) (b:=h.board) (m:=mk) (xs:=xs) (q:=q)
    (δ:=δ) (p:=p) (r:=r) (pool:=pool)
  have id := p0.owner i mi
  rw [←same] at id
  rw [jt.2.2.2,jt.2.1]
  change (if (l.tick δ).desk.s.owner i=(l.tick δ).desk.s.g.block D
      then l.offset+q.key (2*i) else (l.tick δ).desk.s.owner i)=_
  rw [id]
  rfl

include pay in
theorem foliosAfter (prior : Folios sc u s w routes) (zero : w.q k=0) :
    Folios sc u (Zed) (forgetKey w k) routes := by
  have basis := h.originFields (q:=q) (xs:=xs) (pool:=pool) (p:=p) (r:=r) mk same
  have matrix : (Z).desk.shelf.M=(retired h.board k mk).M := Thread.matrix
  exact ⟨h.correspondsAfter mk same prior.correspon,
    h.positionedAfter mk pay zero matrix basis.1 prior.indexed,
    fun _ mj=>(h.frameAfter mk pay mj zero matrix basis.1).settled
      (prior.stored _ (List.mem_of_mem_erase mj))⟩

variable (prior : Folios sc u s w routes) (both : Double s.desk.shelf w)
include pay u0 lay run even canon family free layout good faces wall stock seq rig prior both

theorem reheaded :
    ∃ app : Turnstile sc u (Zed) (forgetKey w k),
      Fork app.corner.family r p (conduit r xs) ∧
      ParityGuard.Outside (Zed).desk.s.g r p ∧
      Folios sc u (Zed) (forgetKey w k) routes ∧
      Double (Zed).desk.shelf (forgetKey w k) := by
  have ready := h.actualPartial mk pay same u0 lay run canon family good faces stock
  have agree := u0.sameOpen lay run ready
  have got := run.unsealed u0.priced lay seq ready rig good.guards
  have start := run.starts u0.priced lay
  have out := run.outside u0.priced lay
  have reg := run.placed
  rw [Log.tintOpen (b:=h.board) (m:=mk)] at got start out reg
  have v : (Z).desk.Unsealed sc := agree.opposed.unsealed got
  have app := h.rearm mk pay same u0 lay run even routes canon family v free layout
    good faces wall stock
  have tree : Fork app.corner.family r p (conduit r xs) :=
    Log.tintedFork (z:=(Z)) (names:=(K)) run.route reg.strip start out app.corner
  have mat : (Z).desk.shelf.M=(retired h.board k mk).M := Thread.matrix
  exact ⟨app,tree,out,h.foliosAfter mk pay same routes prior u0.br.zero,
    h.restoredDouble mk stock.cab both mat⟩

#print axioms correspondsAfter
#print axioms foliosAfter
#print axioms reheaded
end PortChart.Exit.Station
