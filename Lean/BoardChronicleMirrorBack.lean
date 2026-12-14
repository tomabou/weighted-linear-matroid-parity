import BoardChronicleMirrorFold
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


include h mk pay same u0 lay run
include pay top even canon layout
theorem mirrorAfter (app:Turnstile sc u (Zed) (Rest))
    (old:Mirror s w routes) : Mirror (Zed) (Rest) routes := by
  intro i d live tag ne j mj eq slot
  change i∈(Z).desk.shelf.axes at live
  change (Tag) ((Z).desk.s.g.block i)=some d at tag
  change d=w.stalk j at eq
  have oldaxis:=((h.hereAfter mk u0).mp live).1
  have addr:=h.addressAfter (q:=q) (pool:=pool) (r:=r) (p:=p) (xs:=xs) mk same
  by_cases center : (A).g.block i=B
  · have key:=h.visibleName mk pay same u0 top even canon app live tag ne mj eq
    have named:(pool (q.key i)).site i:=by
      rw [layout,key,splitPoolAt]
      exact .inr slot
    by_cases yes:q.key i∈keys q.key xs
    · exact .inl ((h.visitedAt mk same u0 lay run center yes).1.mpr named)
    have oldRole:=(h.dormant mk same u0 lay run center yes).1
    have awake:(K) i=pool (q.key i):=ite_eq_left ((h.slotAfter mk pay u0 live).mpr center)
    refine .inr ⟨Desk.dimIdle.mpr ⟨oldRole,awake.symm ▸ named⟩,?_⟩
    intro x mx _ sameSlot
    change x∈(Z).desk.shelf.axes at mx
    change (Z).desk.s.g.block x=(Z).desk.s.g.block i at sameSlot
    rw [addr,addr,ite_eq_left center] at sameSlot
    have here:(A).g.block x=B:=by
      apply Classical.byContradiction; intro no
      rw [ite_eq_right no] at sameSlot
      have :=below same ((h.hereAfter mk u0).mp mx).1
      omega
    rw [ite_eq_left here] at sameSlot
    change ((K) x).site i
    rw [dictionary,ite_eq_left ((h.slotAfter mk pay u0 mx).mpr here),Nat.add_left_cancel sameSlot]
    exact named
  have off := h.preserved mk same u0 lay run oldaxis center
  have label : s.mark ((A).g.block i)=some d :=
    off.2.2.2.2.2.2.symm.trans ((congrArg (Tag) off.2.1.symm).trans tag)
  rcases old _ _ oldaxis label ne j (List.mem_of_mem_erase mj) eq slot with active|⟨idle,sites⟩
  · exact .inl (off.2.2.2.1.trans active)
  refine .inr ⟨(h.oldRole mk pay same u0 lay run oldaxis center).trans idle,?_⟩
  intro x mx idleX sameSlot
  change x∈(Z).desk.shelf.axes at mx
  change (Z).desk.s.g.block x=(Z).desk.s.g.block i at sameSlot
  rw [addr,off.2.1] at sameSlot
  have outside:(A).g.block x≠B:=by
    intro bad
    rw [ite_eq_left bad] at sameSlot
    have :=below same oldaxis
    omega
  rw [ite_eq_right outside] at sameSlot
  have orig:=((h.hereAfter mk u0).mp mx).1
  have oldIdle:=(h.oldRole mk pay same u0 lay run orig outside).symm.trans idleX
  change ((K) x).site i
  rw [h.outerPool mk pay orig outside]
  exact sites _ orig oldIdle sameSlot

#print axioms mirrorAfter
end PortChart.Exit.Station
