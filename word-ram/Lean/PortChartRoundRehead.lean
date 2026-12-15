import PortChartRoundProtect
/-! The owner of a sealed cut cannot belong to the opened backward
component. Thus its role and marking pass through the actual Schur
retirement and reheading. The forced latch may bury it, never unseal it. -/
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


include h mk pay in
theorem retainedSeal {after : Frontline F P} (rv : SplitView h k mk after.desk after.mark)
    (old : Sealed s w j) : Sealed after (forgetKey w k) j := by
  have ne : j≠k:=fun e=>old.notFalling (e.symm ▸ pay)
  obtain ⟨mj,u₀,tag,role⟩:=old
  have other : (A).g.block (w.link j).1 ≠ (A).g.block (D) := by
    intro eq
    rw [eq] at tag
    have own:=h.flag mk pay
    have name : u₀=D:=Option.some.inj (tag.symm.trans own.1)
    rw [name,own.2] at role
    contradiction
  have ⟨axis,id,_⟩:=h.escrow.marks _ _ tag
  have out : (A).g.block u₀≠(A).g.block (D):=fun eq=>other (id.symm.trans eq)
  exact ⟨h.escrow.unique.mem_erase_iff.mpr ⟨ne,mj⟩,u₀,
    (rv.retained _ (h.escrow.axes mj).1 other).2.trans tag,(rv.retained _ axis out).1.trans role⟩

include h mk pay same u0 lay run even canon family free layout good faces wall stock seq rig prior both
theorem putSeal
    (names : Log.mustFold (Z).desk p r=true→l.FreePair t d)
    (keep : Sealed s w j) :
    let v:=Pocket.put (Out) (Tag) (K) (forgetKey w k)
      (l.remaining h.board k mk q xs) xs r p t d routes
    Sealed v.result.front v.result.book j := by
  have stable : Sealed (Zed) (forgetKey w k) j :=
    h.retainedSeal mk pay (h.shadedView mk pay same u0 lay run) keep
  obtain ⟨app,tree,_,_,_⟩:=h.reheaded mk pay same u0 lay run even routes canon family
    free layout good faces wall stock seq rig prior both
  dsimp only
  unfold Pocket.put Settlement.done
  split
  next hot =>
    have pair:=Thread.free (q:=q) (pool:=pool) (p:=p) (xs:=xs) (t:=t) (d:=d)
      u0.priced (names hot)
    rw [Log.tintOpen (b:=h.board) (m:=mk)] at pair
    have fr : (Zed).desk.shelf.Fresh ((Zed).desk.tag (conduit r xs) t d) :=
      ⟨pair.1,pair.2.1,pair.2.2.1⟩
    have plan:=app.corner.book.plan (b:=app.corner.family) rfl rfl tree (app.corner.free fr)
    have stem : (Zed).desk.s.before (conduit r xs)=some r:=Log.closedStem
    exact stable.fold app.escrow.toNetwork fr plan stem
  exact stable

#print axioms retainedSeal
#print axioms putSeal
end PortChart.Exit.Station
