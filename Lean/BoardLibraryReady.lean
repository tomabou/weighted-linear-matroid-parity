import BoardLibraryRead
/-! Actual release payload, including the exact old table and
signal used for the possible fresh write. This existential only
hides execution details; both the pocket and its storage are fixed. -/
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

variable {storage : Nat→Nat→List Nat}

namespace Pocket

def Prepared (a : Pocket F P) (sc : Scalars P) (u : Input F P)
    (files : Nat→Nat→List Nat) : Prop :=
  ∃ (z : Log F P) (mark : Nat→Option Nat) (pool : Nat→Roster)
    (w : Books P) (kids : List Nat) (xs : Legs) (r p t d : Nat)
    (routes : Nat→List Nat) (storage : Nat→Nat→List Nat),
    let pre := Frontline.mk z.desk mark pool
    let c := conduit r xs
    ∃ app : Turnstile sc u pre w,
      a=put z mark pool w kids xs r p t d routes ∧ files=shelve pre w xs r p t storage ∧
      Library u pre w routes storage ∧
      Fork app.corner.family r p c ∧ ParityGuard.Outside z.desk.s.g r p ∧
      (∀k∈w.cs, z.desk.s.g.block (w.link k).1∈c.keys z.desk.s.g.block → 0<w.q k) ∧
      (Signal z.desk r p → z.desk.shelf.Fresh (z.desk.tag c t d))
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

open PortController (grand)
local notation "Rest" => (forgetKey w k)
variable {storage : Nat→Nat→List Nat}

variable (prior : Folios sc u s w routes) (both : Double s.desk.shelf w)
   (lib : Library u s w routes storage)
include h mk pay same u0 lay run even canon family free layout good faces wall stock seq rig prior both lib

theorem putReady
    (names : Log.mustFold (Z).desk p r=true→l.FreePair t d) :
    (Pocket.put (Out) (Tag) (K) (Rest)
      (l.remaining h.board k mk q xs) xs r p t d routes).Prepared sc u
        (Pocket.shelve (Zed) (Rest) xs r p t storage) := by
  obtain ⟨app,tree,out,_⟩ := h.reheaded mk pay same u0 lay run even routes canon family
    free layout good faces wall stock seq rig prior both
  refine ⟨(Out),(Tag),(K),(Rest),(l.remaining h.board k mk q xs),xs,r,p,t,d,routes,storage,app,rfl,rfl,
    h.libraryAfter mk pay same u0 lay run stock.cab.top even routes canon layout app stock.cab both lib,
    tree,out,fun j mj=>h.conduitPaid mk pay same u0 lay run stock mj,?_⟩
  intro yes
  have hot : Log.mustFold (Z).desk p r=true := by
    rw [Log.mustFold,decide_eq_true_eq]
    exact yes
  have pair := Thread.free (q:=q) (pool:=pool) (p:=p) (xs:=xs) (t:=t) (d:=d)
    u0.priced (names hot)
  rw [Log.tintOpen (b:=h.board) (m:=mk)] at pair
  exact ⟨pair.1,pair.2.1,pair.2.2.1⟩

#print axioms putReady
end PortChart.Exit.Station
