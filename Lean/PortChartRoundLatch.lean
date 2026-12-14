import PortChartRoundOne
/-! A physically forced recut comes with an honest placement certificate:
a unary branch in the new contraction forest wraps only a plain line. -/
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



variable {f : FiveRoundsLedger.Family} {label : Nat→Nat}
open PortController (grand)

def BareLatch (sc : Scalars P) (u : Input F P) (a : Settlement F P) (v : Books P)
    (t d : Nat) :=
  ∃ (pre : Frontline F P) (r p : Nat) (xs : Legs) (app : Turnstile sc u pre v),
    Fork app.corner.family r p (conduit r xs) ∧
    pre.desk.s.before (conduit r xs)=some r ∧
    pre.desk.shelf.Fresh (pre.desk.tag (conduit r xs) t d) ∧
    a.book=v.folder pre.desk (conduit r xs) t d ∧
    (∀i, (conduit r xs).keys pre.desk.s.g.block=[i] → pre.mark i=none)

include h mk pay same u0 lay run even canon family free layout good faces wall stock seq rig prior both
local notation "Final" => (Settlement.done (Out) (Tag) (K) (forgetKey w k)
  (l.remaining h.board k mk q xs) xs r p t d)
theorem putLatch
    (names : Log.mustFold (Z).desk p r=true→l.FreePair t d)
    (place : Chronicle.Placement u w f label) (forest : PortLedger.Forest (grand u) f)
    (spent : (Final).spent=true) :
    BareLatch sc u (Final) (forgetKey w k) t d := by
  obtain ⟨app,tree,_,_,_⟩:=h.reheaded mk pay same u0 lay run even routes canon family
    free layout good faces wall stock seq rig prior both
  rw [Settlement.spentDone] at spent
  have hot : Log.mustFold (Z).desk p r=true:=spent
  have pair:=Thread.free (q:=q) (pool:=pool) (p:=p) (xs:=xs) (t:=t) (d:=d)
    u0.priced (names hot)
  rw [Log.tintOpen (b:=h.board) (m:=mk)] at pair
  have fr : (Zed).desk.shelf.Fresh ((Zed).desk.tag (conduit r xs) t d) :=
    ⟨pair.1,pair.2.1,pair.2.2.1⟩
  have stem : (Zed).desk.s.before (conduit r xs)=some r:=Log.closedStem
  refine ⟨(Zed),r,p,xs,app,tree,stem,fr,?_,?_⟩
  · unfold Settlement.done
    dsimp only
    rw [ite_eq_left spent]
    rfl
  intro i single
  exact h.oneHot mk pay same u0 lay run even routes canon family layout good faces stock
    prior place forest hot single

#print axioms putLatch
end PortChart.Exit.Station
