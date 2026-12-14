import BoardCanonicalCell
import BoardDim
/-!
# Lookup during retirement

Exterior slots inherit their original coordinates (only the parent
address is redirected). Each visited interior unit is a concrete wake;
all other interior units are still dormant.
-/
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


def dictionary (s : Frontline F P) (w : Books P) (k : Nat)
    (q : Tiles) (pool : Nat→Roster) (i : Nat) :=
  if w.sets k i then pool (q.key i) else s.pool i
local notation "K" => (dictionary s w k q pool)
local notation "Shaded" => (Desk.dim (Log.desk (l.openArm h.board k mk δ q pool r p xs)) (dictionary s w k q pool))
include h mk pay same u0 lay run

omit pay in
theorem preserved (mi : i∈s.desk.shelf.axes) (away : (A).g.block i≠B) :
    i∈(Z).desk.shelf.axes ∧
    (Z).desk.s.g.block i=(A).g.block i ∧ (Z).desk.s.g.role i=(A).g.role i ∧
    (Z).desk.s.candidate i=(A).candidate i ∧
    (Z).desk.s.gate ((A).g.block i)=(A).gate ((A).g.block i) ∧
    (Z).desk.s.prev ((A).g.block i)=((A).prev ((A).g.block i)).map (Book.reroute D p) ∧
    (Tag) ((A).g.block i)=s.mark ((A).g.block i) := by
  refine ⟨(h.hereAfter mk u0).mpr ⟨mi,h.oldOutside mk away⟩,?_⟩
  rw [←same] at mi away ⊢
  have z := run.exterior u0.priced lay mi away
  rw [Log.tintOpen (b:=h.board) (m:=mk)] at z
  have tag := h.remarked (children:=occupied w k q.key) mk u0 lay run i mi away
  exact ⟨z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2.1,
    Eq.trans (congrArg (Tag) z.1.symm) tag.2⟩

omit same u0 lay run in
theorem outerPool (mi : i∈s.desk.shelf.axes) (away : (A).g.block i≠B) :
    (K) i=s.pool i := by
  have no : w.sets k i≠true := fun e=>away ((h.tagAll mk pay mi).mp e).1
  exact ite_eq_right no

omit pay in
theorem visibleOutside (mi : i∈s.desk.shelf.axes) (away : (A).g.block i≠B) :
    (Z).desk.s.g.role i=(A).g.role i := (h.preserved mk same u0 lay run mi away).2.2.1

theorem oldRole (mi : i∈s.desk.shelf.axes) (away : (A).g.block i≠B) :
    (Shaded).s.g.role i=(A).g.role i := by
  have raw := h.visibleOutside mk same u0 lay run mi away
  refine (Desk.dimVisible ?_).trans raw
  by_cases idle : (A).g.role i=.idle
  · right
    rw [h.outerPool mk pay mi away]
    exact (h.armed.ready.rest _ mi idle).2.1
  exact .inl (fun e=>idle (raw.symm.trans e))

omit pay in
theorem visited (center : (A).g.block i=B) (visit : q.key i∈keys q.key xs) :
    ∃ x y root lev, (Z).Booked q pool root lev x y ∧ q.key x=q.key i ∧
      (Z).desk.s.g.block i=(Z).desk.s.g.block x ∧ q.key x∈q.units := by
  obtain ⟨⟨x,y⟩,mem,equal⟩ := List.mem_map.mp visit
  change q.key x=q.key i at equal
  have valid := run.route.member mem
  have placed := run.placed
  rw [Log.tintOpen (b:=h.board) (m:=mk)] at placed
  obtain ⟨a,n,book⟩ := Log.Packed.atLeg run.route placed.strip mem
  have own : l.desk.s.g.block x=l.desk.s.g.block D :=
    u0.neg.block _ (lay.reach _ ((Tiles.listed.mp
      (lay.layout.pairFacts valid.1).1).1)).1 (lay.reach _ ((Tiles.listed.mp
        (lay.layout.pairFacts valid.1).1).1)).2
  rw [←same] at center
  change l.desk.s.g.block i=l.desk.s.g.block D at center
  refine ⟨x,y,a,n,book,equal,?_,valid.1.2.1⟩
  rw [Thread.status (b:=h.board) (m:=mk),Thread.status (b:=h.board) (m:=mk),ite_eq_left center,ite_eq_left own,equal]

omit pay in
theorem visitedAt (center : (A).g.block i=B) (visit : q.key i∈keys q.key xs) :
    ((Z).desk.s.candidate i=true ↔ (pool (q.key i)).site i) ∧
    (Z).desk.s.g.role i≠.idle := by
  obtain ⟨x,y,a,n,v,eq,index,_⟩ := h.visited mk same u0 lay run center visit
  rw [←eq]
  exact (v.states _ index).2

omit pay in
theorem dormant (center : (A).g.block i=B) (miss : q.key i∉keys q.key xs) :
    (Z).desk.s.g.role i=.idle ∧ (Z).desk.s.candidate i=false := by
  rw [←same] at center
  change l.desk.s.g.block i=l.desk.s.g.block D at center
  exact u0.unused lay run center miss

#print axioms preserved
#print axioms visitedAt
#print axioms oldRole
#print axioms dormant
end PortChart.Exit.Station
