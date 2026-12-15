import WordFieldOrdinary
import PortChartOwners
import BoardPageRehead
namespace WordField
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Sweeper
open WordOrbit.Address
open FiveStore (Op Store eval dense width)
open FiveStoreBudget (tick tick_spec adds forced run)
open PortOwnership (Owned Lift)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s z y : Frontline F P} {w : Books P}
  {name : Nat→Nat} {S T U : Store F} {i j r d top b n m c k : Nat}
  {es fs : List (Op F)}

def Opening (s z : Frontline F P) (row col bud cap : Nat) :=
  ∃ (y : Frontline F P) (p : Plan) (lost : List Nat),
    y.desk.shelf.Sparse ∧ (∀i,live y i→live s i) ∧
    (∀i,live z i→live s i→live y i) ∧
    Change s y (.openAt row col) [bud] ∧ Change y z p lost ∧ lost.length≤cap

end WordField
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
theorem keepsOutside : WordField.Keeps s (Zed) [D] := by
  intro x y m _ v0 off
  obtain ⟨live,eq,_⟩:=h.escrow.marks _ _ v0.2
  have away:(A).g.block x≠B:=by
    intro e
    exact off (List.mem_singleton.mpr
      (Option.some.inj (v0.2.symm.trans ((congrArg s.mark e).trans (h.flag mk pay).1))))
  have left:=h.preserved mk same u0 lay run m away
  have right:=h.preserved mk same u0 lay run live (fun e=>away (eq.symm.trans e))
  refine ⟨left.1,right.1,v0.1,?_⟩
  change (Tag) ((Z).desk.s.g.block x)=some y
  rw [left.2.1,left.2.2.2.2.2.2,v0.2]

theorem opensAt : WordField.Change s (Zed)
    (.openAt (w.link k).1 (w.link k).2) [D] := by
  refine ⟨h.keepsOutside mk pay same u0 lay run,?_⟩
  intro x mx y my
  have perm := Thread.axes (pool:=pool) (p:=p) (xs:=xs) (q:=q) u0.priced
  rw [Log.tintOpen (b:=h.board) (m:=mk)] at perm
  change (Z).desk.shelf.axes.Perm (retired h.board k mk).w.panel at perm
  change (Z).desk.shelf.M x y=_
  rw [Thread.matrix (s:=l) (b:=h.board) (m:=mk)]
  have a : x∈(retired h.board k mk).w.panel := perm.mem_iff.mp mx
  have b : y∈(retired h.board k mk).w.panel := perm.mem_iff.mp my
  rw [←WordField.openAt]
  exact ite_eq_left ⟨a,b⟩

variable (prior : Folios sc u s w routes) (both : Double s.desk.shelf w)
include even canon family free layout good faces wall stock seq rig prior both

theorem fieldOpen
    (names : Log.mustFold (Z).desk p r=true→l.FreePair t d) :
    let v:=Pocket.put (Out) (Tag) (K) (forgetKey w k)
      (l.remaining h.board k mk q xs) xs r p t d routes
    WordField.Opening s v.result.front (w.link k).1 (w.link k).2 D q.units.length := by
  obtain ⟨app,tree,_,_,_⟩:=h.reheaded mk pay same u0 lay run even routes canon family
    free layout good faces wall stock seq rig prior both
  have use (hot:Log.mustFold (Z).desk p r=true) :
      (Zed).desk.shelf.Fresh ((Zed).desk.tag (conduit r xs) t d) := by
    have pair:=Thread.free (q:=q) (pool:=pool) (p:=p) (xs:=xs) (t:=t) (d:=d)
      u0.priced (names hot)
    rw [Log.tintOpen (b:=h.board) (m:=mk)] at pair
    exact ⟨pair.1,pair.2.1,pair.2.2.1⟩
  have small : ∀i,WordField.live (Zed) i→WordField.live s i :=
    fun _ m=>((h.hereAfter (q:=q) (pool:=pool) (xs:=xs) (p:=p) mk u0).mp m).1
  have changed:=h.opensAt mk pay same u0 lay run
  have sparse := app.corner.sparse
  unfold Pocket.put Settlement.done
  dsimp only
  split
  next hot =>
    have fr:=use hot
    have plan:=app.corner.book.plan (b:=app.corner.family) rfl rfl tree (app.corner.free fr)
    refine ⟨(Zed),_,_,sparse,small,?_,changed,WordField.latchStep sparse fr plan,?_⟩
    · intro i m old
      have z : i∈((Zed).desk.shelf.applyClip ((Zed).desk.tag (conduit r xs) t d)).axes := m
      rcases Shelf.axisRead.mp z with present|⟨_,pair⟩
      · exact present
      change i∈s.desk.shelf.axes at old
      rw [←same] at old
      change i=t ∨ i=d at pair
      exact False.elim (pair.elim (fun eq=>(names hot).1 (eq ▸ old))
        (fun eq=>(names hot).2.1 (eq ▸ old)))
    · apply Nat.le_trans (Sweeper.Evict.bound _ _ _)
      simpa only [conduit,Cutout.keys,ite_true,List.nil_append,List.length_map,List.length_reverse]
        using run.bound
  refine ⟨(Zed),.idle,[],sparse,small,fun _ m _=>m,changed,?_,Nat.zero_le _⟩
  exact ⟨fun _ _ m n req _=>⟨m,n,req⟩,
    fun i _ j _=>congrFun (congrFun (WordField.idle (Zed).desk.shelf.M) i) j⟩

#print axioms fieldOpen
end PortChart.Exit.Station
