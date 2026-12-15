import BoardPaymentGroups
/-!
The normalized relaunch after routing a whole chain. All the cases are
selected by the same executable arm and single physical test. This is the
proof on the paid, price-aligned representation.
-/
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
include h mk pay same u0 lay run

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

variable [LT P] [Std.LawfulOrderLT P] [DecidableEq P]
  (seq : Along q graph0 pool g e p xs) (rig : Rigid q graph0 h.board)
local notation "Out" => (Log.shade (Z) (K))
open ParityGrowthFork ParityUnits
include even canon family free layout good faces wall stock seq rig

set_option maxHeartbeats 1100000 in
theorem stationComplete
    (names : Log.mustFold (Z).desk p r=true→l.FreePair t d) :
    (Settlement.done (Out) (Tag) (K) (forgetKey w k)
      (l.remaining h.board k mk q xs) xs r p t d).Sound sc u l δ := by
  have ready := h.actualPartial mk pay same u0 lay run canon family good faces stock
  have agree := u0.sameOpen lay run ready
  have got := run.unsealed u0.priced lay seq ready rig good.guards
  have start := run.starts u0.priced lay
  have out := run.outside u0.priced lay
  have reg := run.placed
  have ct := run.counts u0.priced lay
  rw [Log.tintOpen (b:=h.board) (m:=mk)] at got start out reg ct
  have v : (Z).desk.Unsealed sc := agree.opposed.unsealed got
  have app := h.rearm mk pay same u0 lay run even routes canon family v free layout
    good faces wall stock
  have tree : Fork app.corner.family r p (conduit r xs) :=
    Log.tintedFork (z:=(Z)) (names:=(K)) run.route reg.strip start out app.corner
  have cold : ¬Signal (Out).desk r p → (Out).desk.LiveState sc := by
    intro no
    have clear := run.clear u0.priced lay seq ready rig good.guards
      (mt (u0.resonance lay run ready).mp no)
    rw [Log.tintOpen (b:=h.board) (m:=mk)] at clear
    exact Desk.dimLive (agree.opposed.live clear)
  have path : Adjust sc (l.tick δ) (Out) :=
    .thenDo (.edits (u0.history good lay run)) Desk.dimHistory
  have queue : (Out).desk.waiting ⊆ l.desk.waiting ++ l.remaining h.board k mk q xs :=
    fun _ m=>ct.mem_iff.mp (Log.shadedWaiting (z:=(Z)) (names:=(K)) m)
  have nd := Log.separate (s:=l) (b:=h.board) (m:=mk) (q:=q) (xs:=xs)
  refine Settlement.sound app tree out cold path queue nd ?_
  intro yes
  have pair := Thread.free (q:=q) (pool:=pool) (p:=p) (xs:=xs) (t:=t) (d:=d)
    u0.priced (names yes)
  rw [Log.tintOpen (b:=h.board) (m:=mk)] at pair
  exact pair

#print axioms stationComplete
end PortChart.Exit.Station
