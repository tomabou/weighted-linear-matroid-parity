import BoardSmallUnit
/-!
# Dormant arrays are locally rekeyed, not guessed

The full family of pre-registered children includes those untouched by
the BR4 path. No old exterior key or dormant port list is rebuilt.
-/
namespace ForestLine.Executable.Desk
open Lean.Grind ParityPrice ParityCode ForestChain
variable {F P : Type} [IntModule P] [LE P]
  {a b : Desk F P} {k : Nat} {p : Roster} {sc : Scalars P}

theorem Resting.dimAgain {w : Nat→Roster} (h : a.Resting sc p k) :
    (a.dim w).Resting sc p k := ⟨h.apart,h.active,h.live,h.node⟩
end ForestLine.Executable.Desk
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
include h mk pay same u0 lay run

variable (top : Topology w) (even : u.m%2=0)
  (routes : Nat→List Nat)
  (canon : q.key=splitKey u w k)
  (c : Census h k q.key pool)


def Family (h : Station sc u s w) (k : Nat) (l : Log F P)
    (q : Tiles) (pool : Nat→Roster) :=
  ∀ i∈h.board.w.panel, w.sets k i=true → i≠tip h.board.w k →
    Child l h.board k q sc (pool (q.key i)) (q.key i)

variable (family : Family h k l q pool)
omit same pay lay run in
include family in
theorem unitFamily (mi : i∈(Z).desk.shelf.axes) (on : w.sets k i=true) :
    Child l h.board k q sc (pool (q.key i)) (q.key i) := by
  obtain ⟨old,off⟩ := (h.hereAfter mk u0).mp mi
  exact family _ (h.rowOrder.mem_iff.mp old) on (fun e=>off (e.symm ▸ RebuildMove.tipSlot _ _))

omit lay run in
include family in
theorem childRoster (mi : i∈(Z).desk.shelf.axes) (on : w.sets k i=true) :
    (Z).desk.Resting sc (pool (q.key i)) ((Z).desk.s.g.block i) := by
  rw [(h.insideIndex mk pay same u0 (j:=q.key i) mi).mpr ⟨on,rfl⟩]
  exact h.reentry mk u0 (h.unitFamily mk u0 family mi on)

include family in
theorem quietAgain : (Shaded).Quiet (K) := by
  intro i mi idle j site
  change i∈(Z).desk.shelf.axes at mi
  by_cases center : (A).g.block i=B
  · have on := (h.slotAfter mk pay u0 mi).mpr center
    have dormant := (h.idleInside mk pay same u0 lay run mi on).mp idle
    rw [h.poolInside mk pay same u0 mi on mi rfl] at site
    obtain ⟨mj,eq⟩ := (h.childRoster mk pay same u0 family mi on).live _ site
    have addr := (h.insideIndex mk pay same u0 (j:=q.key i) mi).mpr ⟨on,rfl⟩
    have info := (h.insideIndex mk pay same u0 mj).mp (eq.trans addr)
    exact (h.idleInside mk pay same u0 lay run mj info.1).mpr (by rw [info.2];exact ⟨dormant.1,site⟩)
  have ai := ((h.hereAfter mk u0).mp mi).1
  have old := (h.oldRole mk pay same u0 lay run ai center).symm.trans idle
  rw [h.outerPool mk pay ai center] at site
  obtain ⟨mj,eq⟩ := (h.armed.ready.rest _ ai old).1.live _ site
  have away : (A).g.block j≠B := fun e=>center (eq.symm.trans e)
  exact (h.oldRole mk pay same u0 lay run mj away).trans (h.armed.quiet _ ai old _ site)

include family c top even canon in
theorem sleepingAgain : (Shaded).Sleeping sc (Tag) (K) := by
  intro i mi idle
  change i∈(Z).desk.shelf.axes at mi
  refine ⟨?_,(Desk.dimIdle.mp idle).2,?_⟩
  · apply Desk.Resting.dimAgain
    change (Z).desk.Resting sc ((K) i) ((Z).desk.s.g.block i)
    by_cases center : (A).g.block i=B
    · have on := (h.slotAfter mk pay u0 mi).mpr center
      rw [h.poolInside mk pay same u0 mi on mi rfl]
      exact h.childRoster mk pay same u0 family mi on
    have ai := ((h.hereAfter mk u0).mp mi).1
    have old := (h.oldRole mk pay same u0 lay run ai center).symm.trans idle
    rw [h.outerPool mk pay ai center,(h.preserved mk same u0 lay run ai center).2.1]
    exact h.outerRest mk same u0 lay run center (h.armed.ready.rest _ ai old).1
  change (match (Tag) ((Z).desk.s.g.block i) with
    | none => (Z).desk.Lone ((Z).desk.s.g.block i)
    | some d => (Z).desk.spareBud d ∧ d=((K) i).stem)
  by_cases center : (A).g.block i=B
  · have on := (h.slotAfter mk pay u0 mi).mpr center
    cases tag : (Tag) ((Z).desk.s.g.block i) with
    | none => exact h.loneCell mk pay same u0 top even canon c mi on tag
    | some d =>
      rw [h.poolInside mk pay same u0 mi on mi rfl]
      exact ⟨h.accessBud mk pay same u0 c tag,h.markedStem mk pay same u0 mi on tag⟩
  have ai := ((h.hereAfter mk u0).mp mi).1
  have old := (h.oldRole mk pay same u0 lay run ai center).symm.trans idle
  obtain ⟨_,addr,_,_,_,_,label⟩ := h.preserved mk same u0 lay run ai center
  rw [h.outerPool mk pay ai center,addr,label]
  have prev := (h.armed.ready.rest _ ai old).2.2
  cases tag : s.mark ((A).g.block i) with
  | none => rw [tag] at prev;exact h.oldLone mk same u0 mi center prev
  | some d =>
    rw [tag] at prev
    exact ⟨h.accessBud mk pay same u0 c (label.trans tag),prev.2⟩

#print axioms childRoster
#print axioms quietAgain
#print axioms sleepingAgain
end PortChart.Exit.Station
