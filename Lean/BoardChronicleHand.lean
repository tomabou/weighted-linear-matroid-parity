import BoardChronicleOpen
import PortChartOwners
import BoardPageRehead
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

/-- A pre-latch view of one actual opening, useful even when the hot
recut is not performed. Old donor implications include off-axis i. -/
def HandOver (sc:Scalars P) (u:Input F P) (s:Frontline F P) (w:Books P) (k:Nat)
    (short:RebuildLive.State F (Lex P)) (t d:Nat) (routes:Nat→List Nat) (h0:Pocket F P) :=
  ∃ (z:Log F P) (mark:Nat→Option Nat) (pool:Nat→Roster) (xs:Legs) (r p:Nat),
    let pre := Frontline.mk z.desk mark pool
    h0=Pocket.put z mark pool (forgetKey w k) h0.result.kids xs r p t d routes ∧
    ∃app:Turnstile sc u pre (forgetKey w k),
    Fork app.corner.family r p (conduit r xs) ∧
    ParityGuard.Outside pre.desk.s.g r p ∧
    pre.desk.shelf.B=s.desk.shelf.B ∧ pre.desk.shelf.N=s.desk.shelf.N ∧
    pre.desk.shelf.D=RebuildRep.D short.w ∧ pre.desk.shelf.E=RebuildRep.E short.w ∧
    pre.desk.shelf.M=short.M ∧ pre.desk.shelf.K=s.desk.shelf.K ∧
    (∀i j,PortChart.Exit.owns s.desk s.mark i j→j≠w.stalk k→PortChart.Exit.owns pre.desk pre.mark i j) ∧
    (h0.result.spent=true→pre.desk.shelf.Fresh (pre.desk.tag (conduit r xs) t d))

include h mk pay same u0 lay run
theorem holdsOwners (x y:Nat) (v0:PortChart.Exit.owns s.desk s.mark x y) (off:y≠D) :
    PortChart.Exit.owns (Shaded) (Tag) x y := by
  obtain ⟨live,eq,_⟩:=h.escrow.marks _ _ v0.2
  have away:(A).g.block x≠B:=by
    intro e
    exact off (Option.some.inj (v0.2.symm.trans ((congrArg s.mark e).trans (h.flag mk pay).1)))
  have col:=(h.preserved mk same u0 lay run live (fun e=>away (eq.symm.trans e))).2.2.2.2.2.2
  rw [eq] at col
  refine ⟨v0.1,?_⟩
  change (Tag) ((Z).desk.s.g.block x)=some y
  rw [h.addressAfter mk same,ite_eq_right away,col,v0.2]

variable (prior : Folios sc u s w routes) (both : Double s.desk.shelf w)
include even canon family free layout good faces wall stock seq rig prior both

theorem putOver
    (names : Log.mustFold (Z).desk p r=true→l.FreePair t d) :
    let v:=Pocket.put (Out) (Tag) (K) (forgetKey w k)
      (l.remaining h.board k mk q xs) xs r p t d routes
    HandOver sc u s w k (retired h.board k mk) t d routes v ∧
      (l.Guarded s.mark→v.result.log.Guarded v.result.front.mark) := by
  obtain ⟨app,tree,external,_,_⟩:=h.reheaded mk pay same u0 lay run even routes canon family
    free layout good faces wall stock seq rig prior both
  have use (hot:Log.mustFold (Z).desk p r=true) :
      (Zed).desk.shelf.Fresh ((Zed).desk.tag (conduit r xs) t d) := by
    have pair:=Thread.free (q:=q) (pool:=pool) (p:=p) (xs:=xs) (t:=t) (d:=d)
      u0.priced (names hot)
    rw [Log.tintOpen (b:=h.board) (m:=mk)] at pair
    exact ⟨pair.1,pair.2.1,pair.2.2.1⟩
  dsimp only
  constructor
  · have tab: (Zed).desk.shelf =
        ForestLine.Executable.Shelf.mk s.desk.shelf.B s.desk.shelf.N
          (RebuildRep.D (retired h.board k mk).w) (RebuildRep.E (retired h.board k mk).w)
          (retired h.board k mk).M s.desk.shelf.K:=by
      change (Z).desk.shelf=_
      rw [(Thread.table (s:=l) (b:=h.board) (k:=k) (m:=mk) (xs:=xs) (q:=q)
        (δ:=δ) (p:=p) (r:=r) (pool:=pool)).1]
      rw [←same];rfl
    have tabB:=congrArg ForestLine.Executable.Shelf.B tab
    have tabN:=congrArg ForestLine.Executable.Shelf.N tab
    have tabD:=congrArg ForestLine.Executable.Shelf.D tab
    have tabE:=congrArg ForestLine.Executable.Shelf.E tab
    have tabM:=congrArg ForestLine.Executable.Shelf.M tab
    have tabK:=congrArg ForestLine.Executable.Shelf.K tab
    refine ⟨(Out),(Tag),(K),xs,r,p,?_,app,tree,external,tabB,
      tabN,tabD,tabE,tabM,
      tabK,h.holdsOwners mk pay same u0 lay run,?_⟩
    · unfold Pocket.put
      rw [Settlement.kidsDone]
    change (Settlement.done (Out) (Tag) (K) (forgetKey w k)
      (l.remaining h.board k mk q xs) xs r p t d).spent=true→_
    rw [Settlement.spentDone]
    exact use
  intro prev
  have stable:=h.guardedAfter mk pay same u0 lay run faces app prev
  unfold Pocket.put Settlement.done
  split
  next hot =>
    have fr:=use hot
    have plan:=app.corner.book.plan (b:=app.corner.family) rfl rfl tree (app.corner.free fr)
    exact stable.recut app.corner plan fr
  exact stable

#print axioms holdsOwners
#print axioms putOver
end PortChart.Exit.Station
