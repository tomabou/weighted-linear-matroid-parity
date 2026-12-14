import BoardLibraryMember
/-! Every old gate behind the arm's forced zero-step contraction is
strictly paid. No claim is made about unrelated simultaneous ties. -/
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


include h mk pay same u0 lay run stock
theorem conduitPaid (mj : j∈(Rest).cs)
    (listed : (Zed).desk.s.g.block ((Rest).link j).1 ∈ (conduit r xs).keys (Zed).desk.s.g.block) :
    0<(Rest).q j := by
  apply h.childPaid mk pay stock.mass mj
  let shell := h.shellAfter (q:=q) (pool:=pool) (xs:=xs) (p:=p) mk same u0 stock.cab.top
  have present : (w.link j).1∈(Z).desk.shelf.axes :=
    List.mem_append_left _ (List.mem_append_right _ (shell.endsOf mj).1)
  have old := ((h.hereAfter mk u0).mp present).1
  change (Z).desk.s.g.block (w.link j).1 ∈ (conduit r xs).keys (Z).desk.s.g.block at listed
  simp only [conduit,Cutout.keys,↓reduceIte,List.nil_append] at listed
  obtain ⟨y,my,eq⟩ := List.mem_map.mp listed
  obtain ⟨⟨x,y⟩,hm,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp my)
  have valid := (run.route.member hm).swap
  have area := lay.reach _ (Tiles.listed.mp (lay.layout.pairFacts valid.1).1).1
  have internal : l.desk.s.g.block y=l.desk.s.g.block D := u0.neg.block _ area.1 area.2
  rw [←same] at old ⊢
  change l.desk.s.g.block (w.link j).1=l.desk.s.g.block D
  by_cases on : l.desk.s.g.block (w.link j).1=l.desk.s.g.block D
  · exact on
  change (Z).desk.s.g.block y=(Z).desk.s.g.block (w.link j).1 at eq
  rw [Thread.status (b:=h.board) (m:=mk),Thread.status (b:=h.board) (m:=mk),
    ite_eq_left internal,ite_eq_right on] at eq
  exact False.elim (l.smallerBlock (q.key y) old eq.symm)

#print axioms conduitPaid
end PortChart.Exit.Station
