import BoardPlainAgain
/-!
# Complete normalized desk following a dormant-aware re-entry

Every condition except protection is proved before the optional
determinant fold. In the cold branch there is no such fold.
The extra stock is the pre-retirement invariant needed for subsequent
negative releases; topology and all reservations are recomputed.
-/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ForestLine.Executable BoardCalendar PortPivot
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {u : Input F P} {s : Frontline F P} {sc : Scalars P} {w : Books P}

structure SleepingStock (s : Frontline F P) (w : Books P) : Prop where
  cab : Cabinet s w
  vault : Reserve s.desk s.mark w
  prior : Ceiling s.desk w
  mass : Substantial s.desk s.mark w

structure Turnstile (sc : Scalars P) (u : Input F P) (s : Frontline F P) (w : Books P) : Prop where
  corner : s.desk.Unsealed sc
  side : s.desk.Oriented
  table : s.desk.shelf.Grounded (normalized u) u.rows (ends (graph u))
  active : s.desk.Facing sc s.mark
  rest : s.desk.Sleeping sc s.mark s.pool
  quiet : s.desk.Quiet s.pool
  escrow : Escrow sc u s.desk s.mark w
  shield : Shield s.desk s.pool
  ports : Ports s.desk s.mark w
  plain : Plain u s.desk s.mark
  free : Free u s.desk s.mark
  stock : SleepingStock s w

structure Mounted (sc : Scalars P) (u : Input F P) (s : Frontline F P) (w : Books P) : Prop where
  st : Station sc u s w
  free : Free u s.desk s.mark
  stock : SleepingStock s w

theorem Turnstile.close (h : Turnstile sc u s w) (live : s.desk.LiveState sc) :
    Mounted sc u s w :=
  ⟨⟨⟨⟨live,h.side,h.table,h.active,h.rest⟩,h.quiet⟩,
    h.escrow,h.shield,h.ports,h.plain⟩,h.free,h.stock⟩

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

include free stock even canon layout family good faces wall
include v in
theorem rearm : Turnstile sc u (Zed) (forgetKey w k) := by
  have c : Census h k q.key pool := by
    rw [canon,layout]
    exact h.censusActual (q:=q) (pool:=pool) (xs:=xs) (p:=p) mk pay same u0 stock.cab.top even routes
  have co : Cohort h k q.key := by
    rw [canon]
    exact h.cohortActual (q:=q) (pool:=pool) (xs:=xs) (p:=p) mk same u0 stock.cab.top
  have net := h.netAgain (p:=p) (xs:=xs) mk pay same u0 stock.mass co c
  have escrow := h.escrowAgain mk same u0 lay run good v.bound net
  have split := h.shadedView mk pay same u0 lay run
  refine ⟨Desk.dimUnsealed v,h.orientedAfter mk same,h.groundedAfter mk same u0,
    Desk.dimFacing (h.facingAgain mk pay same u0 lay run stock.cab.top even canon c family v),
    h.sleepingAgain mk pay same u0 lay run stock.cab.top even canon c family,
    h.quietAgain mk pay same u0 lay run family,escrow.shaded,
    h.shieldAgain mk pay same u0 lay run wall,h.shadedPorts mk pay same u0 lay run c faces v,
    h.plainAgain mk pay same u0 lay run stock.cab.top even routes canon c v free layout,
    h.freeAgain mk pay same u0 lay run free,?_⟩
  exact ⟨⟨orderedAfter k stock.cab.top,h.protectedAfter mk pay stock.cab split⟩,
    h.reserveAfter mk pay stock.cab stock.vault split,
    h.ceilingAfter (q:=q) (pool:=pool) (p:=p) (xs:=xs) mk same u0 stock.prior,
    h.substantialAfter mk pay stock.mass split⟩

theorem rearmed (live : (Z).desk.LiveState sc) : Mounted sc u (Zed) (forgetKey w k) :=
  (h.rearm mk pay same u0 lay run even routes canon family live.unsealed free layout
    good faces wall stock).close (Desk.dimLive live)

#print axioms rearm
#print axioms rearmed
end PortChart.Exit.Station
