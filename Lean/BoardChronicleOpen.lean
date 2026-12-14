import BoardChronicleShield
import BoardLibraryMember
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

open PortController (grand)
local notation "Rest" => (forgetKey w k)
variable {storage : Nat→Nat→List Nat}


include h mk pay same u0 lay run faces
theorem guardedAfter (app:Turnstile sc u (Zed) (Rest))
    (prev:l.Guarded s.mark) : (Out).Guarded (Tag) := by
  have tag:=h.flag mk pay
  have live:=h.armed.ready.live.live tag.2
  have active:l.Dark (l.desk.s.g.block D):=by
    apply prev.uni.active prev.rev
    · change D∈(l.tick δ).desk.shelf.axes
      rw [same];exact live
    · change (l.tick δ).desk.s.g.role D=.plus
      rw [same];exact tag.2
    · change s.mark ((l.tick δ).desk.s.g.block D)=some D
      rw [same];exact tag.1
  have warm:(l.spread h.board k mk δ q p xs.length).Covered :=
    Log.coveredDrop (owner:=fun i=>l.offset + q.key (2*i)) (s:=l.tick δ) prev.cov (h.chart same) u0.part active
  have cov:(Z).Covered:=warm.cascadeStep
  have uni:(l.spread h.board k mk δ q p xs.length).Uniform:=
    u0.priced.spreadUniform (p:=p) (width:=xs.length) (q:=q) prev.uni
  refine ⟨?_,fun i m ri=>cov i m (Desk.dimIdle.mp ri).1,uni.cascadeStep⟩
  intro i plus label
  change (Tag) ((Z).desk.s.g.block i)=some i at label
  have yes : (Z).desk.s.g.role i=.plus:=Desk.dimPlus.mp plus
  have ax:i∈(Z).desk.shelf.axes:=app.corner.live plus
  have old:=((h.hereAfter mk u0).mp ax).1
  have bit:l.finalStage i=false:=by
    by_cases center : (A).g.block i=B
    · apply active i
      · change i∈(l.tick δ).desk.shelf.axes;rw [same];exact old
      change (l.tick δ).desk.s.g.block i=(l.tick δ).desk.s.g.block D
      rw [same];exact center
    have ext:=h.preserved mk same u0 lay run old center
    have si: (A).g.role i=.plus:=ext.2.2.1.symm.trans yes
    rw [ext.2.1,ext.2.2.2.2.2.2] at label
    exact prev.rev.bumped δ i (by rw [same];exact si) (by rw [same];exact label)
  change (Z).finalStage i=false
  apply Log.returned (q:=q) (pool:=pool) (s:=l.spread h.board k mk δ q p xs.length) (r:=r) (xs:=xs)
  · simpa [Log.spread,Log.rebind,Log.expand,Log.enter,Log.tick] using bit
  intro a b mem equal stem
  have mv:=run.route.member mem
  have fixed:=run.placed
  rw [Log.tintOpen (b:=h.board) (m:=mk)] at fixed
  obtain ⟨root,lev,book⟩:=Log.Packed.atLeg run.route fixed.strip mem
  have force:=(book.states i equal).1.mp yes
  have on:(A).g.block a=B:=by
    have reach:=lay.reach _ ((Tiles.listed.mp (lay.layout.pairFacts mv.1).1).1)
    rw [←same];exact u0.neg.block _ reach.1 reach.2
  change (Z).desk.s.g.block i=(Z).desk.s.g.block a at equal
  rw [equal,h.addressAfter mk same,ite_eq_left on] at label
  rcases h.readName same label with ⟨lt,_⟩|⟨j,addr,_,home⟩
  · omega
  have eq:=Nat.add_left_cancel addr
  subst j
  rw [Roster.send,ite_eq_left stem,←home] at force
  exact faces.apart _ mv.1.2.1 force

#print axioms guardedAfter
end PortChart.Exit.Station
