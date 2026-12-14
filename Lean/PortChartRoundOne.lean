import PortChartRoundOpposed
/-! The physical re-heading cannot return exactly one fully marked leg
when its exit is in resonance with the parent. -/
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
include h mk pay same u0 lay run even canon family layout good faces stock prior
theorem oneHot (place : Chronicle.Placement u w f label)
    (forest : PortLedger.Forest (grand u) f)
    (hot : Log.mustFold (Z).desk p r=true)
    (single : (conduit r xs).keys (Z).desk.s.g.block=[i]) : (Tag) i=none := by
  have pair : Driven q pool e p ∧ (Z).desk.s.g.block p=i := by
    obtain ⟨a,m,v⟩:=run.route.first
    obtain ⟨b,n,_⟩:=run.route.last
    have len:=congrArg List.length single
    simp [conduit,Cutout.keys] at len
    obtain ⟨z,shape⟩:=List.length_eq_one_iff.mp len
    rw [shape] at m n single
    have ap:=Prod.mk.inj ((List.mem_singleton.mp m).trans (List.mem_singleton.mp n).symm)
    rw [ap.2] at v
    have z₀:=(List.mem_singleton.mp n).symm
    rw [z₀] at single
    exact ⟨v,by simpa [conduit,Cutout.keys,shape,z₀] using single⟩
  have ready := h.actualPartial mk pay same u0 lay run canon family good faces stock
  have high : Signal (Z).desk r p:=by
    rw [Log.mustFold,decide_eq_true_eq] at hot
    exact hot
  have fee:=(u0.resonance lay run ready).mpr high
  have tie:=fee.1
  rw [(Thread.table (s:=l.before h.board δ) (b:=h.board) (k:=k) (m:=mk)
    (q:=q) (pool:=pool) (xs:=xs) (p:=p) (r:=r) (δ:=δ)).2.2.1] at tie
  have costs : Reopen.H w e=Reopen.H w p:=by
    change ((l.before h.board δ).desk.bump δ).s.g.h r +
      ((l.before h.board δ).desk.bump δ).s.g.h p = 0 at tie
    have tie₀:=run.arm.tight
    have eq : ((l.before h.board δ).desk.bump δ).s.g.h e=
        ((l.before h.board δ).desk.bump δ).s.g.h p:=by grind only
    rw [u0.priced.map (insidePanel u0.br.toExt run.arm.entry),
      u0.priced.map (insidePanel u0.br.toExt run.arm.exit)] at eq
    exact eq
  have before:=insidePanel u0.br.toExt run.arm.exit
  obtain ⟨na,nb⟩:=oldAway u0.br.toExt run.arm.exit
  have nt : p≠T:=fun z=>(show RebuildGeometry.slot h.board.w k p from
    z.symm ▸ RebuildMove.tipSlot _ k).elim na nb
  have code:=h.splitCode mk even stock.cab.top
    (h.carriers (q:=q) (pool:=pool) (xs:=xs) (p:=p) mk pay even same u0 stock.cab.top)
    before run.arm.target nt
  rw [←canon] at code
  have loc := ((h.tagAll mk pay (h.rowOrder.mem_iff.mpr before)).mp run.arm.target).1
  have id : i=l.offset+q.key p:=by
    rw [←pair.2, h.addressAfter (q:=q) (pool:=pool) (xs:=xs) (p:=p) (r:=r) mk same,ite_eq_left loc]
  rcases code with ⟨lo,_⟩|⟨j,child,tag⟩
  · have empty : occupied w k q.key (q.key p)=false:=by
      apply Bool.eq_false_iff.mpr
      intro full
      have cen:=h.censusActual (q:=q) (pool:=pool) (p:=p) (xs:=xs)
        mk pay same u0 stock.cab.top even routes
      rw [canon] at full lo
      obtain ⟨j,mj,head,_⟩:=cen.head _ full
      rw [splitPool,ite_eq_left lo] at head
      have real:=PortLaunch.fullPair even lo
      have shell:=h.shellAfter (q:=q) (pool:=pool) (xs:=xs) (p:=p) mk same u0 stock.cab.top
      have notReal:=shell.budNotReal mj (bothEnds real).1
      exact notReal head
    rw [id,remarks]
    dsimp only
    rw [ite_eq_right (by omega),Nat.add_sub_cancel_left,empty]
    rfl
  have incoming:=pair.1.2
  rw [←pair.1.1.1,tag,layout,splitPoolAt] at incoming
  rcases incoming with ⟨stem,out⟩|⟨out,stem⟩
  · change e=w.stalk j at stem
    rw [stem] at costs
    exact False.elim (h.noPeerTie stock.cab.top prior even place forest mk child out costs.symm)
  change p=w.stalk j at stem
  rw [stem] at costs
  exact False.elim (h.noPeerTie stock.cab.top prior even place forest mk child out costs)

#print axioms oneHot
end PortChart.Exit.Station
