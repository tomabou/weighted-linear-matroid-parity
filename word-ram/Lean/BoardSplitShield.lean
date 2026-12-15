import BoardPlacements
/-!
# Every exterior receiver after the actual Schur split is exposed

The release does not mark silent coordinates idle. A visited block
advertises its exact book sites. In a dormant block only these sites
remain idle. Exterior exposure follows from the old normalized shield.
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
local notation "K" => (dictionary s w k q pool)
local notation "Shaded" => (Desk.dim (Log.desk (l.openArm h.board k mk δ q pool r p xs)) (dictionary s w k q pool))
include h mk pay same u0 lay run


omit lay run in
theorem poolInside (mi : i∈(Z).desk.shelf.axes) (on : w.sets k i=true)
    (mj : j∈(Z).desk.shelf.axes) (eq : (Z).desk.s.g.block j=(Z).desk.s.g.block i) :
    (K) j=pool (q.key i) := by
  have a := (h.insideIndex mk pay same u0 (j:=q.key i) mi).mpr ⟨on,rfl⟩
  have b := (h.insideIndex mk pay same u0 (j:=q.key i) mj).mp (eq.trans a)
  rw [dictionary,ite_eq_left b.1,b.2]

theorem idleInside (mi : i∈(Z).desk.shelf.axes) (on : w.sets k i=true) :
    (Shaded).s.g.role i=.idle ↔
      q.key i∉keys q.key xs ∧ (pool (q.key i)).site i := by
  have center := (h.slotAfter mk pay u0 mi).mp on
  rw [Desk.dimIdle,h.poolInside mk pay same u0 mi on mi rfl]
  constructor
  · rintro ⟨idle,site⟩
    exact ⟨fun e=>(h.visitedAt mk same u0 lay run center e).2 idle,site⟩
  rintro ⟨miss,site⟩
  exact ⟨(h.dormant mk same u0 lay run center miss).1,site⟩

theorem shieldOutside (mi : i∈(Z).desk.shelf.axes) (away : (A).g.block i≠B)
    (old : Exposed s.desk s.pool i) : Exposed (Shaded) (K) i := by
  have ai := ((h.hereAfter mk u0).mp mi).1
  obtain ⟨_,bi,_,ci,_⟩ := h.preserved mk same u0 lay run ai away
  rcases old with cand|⟨idle,cover⟩
  · exact .inl (ci.trans cand)
  refine .inr ⟨(h.oldRole mk pay same u0 lay run ai away).trans idle,?_⟩
  intro j mj silent ij
  have aj := ((h.hereAfter mk u0).mp (show j∈(Z).desk.shelf.axes from mj)).1
  have bj := (h.outsideIndex (q:=q) (pool:=pool) (xs:=xs) (p:=p) (r:=r)
    mk same (below same ai) away).mp (ij.trans bi)
  have out : (A).g.block j≠B := fun e=>away (bj.symm.trans e)
  have prior := (h.oldRole mk pay same u0 lay run aj out).symm.trans silent
  rw [h.outerPool mk pay aj out]
  exact cover j aj prior bj

theorem shieldAgain (wall : Cover h k q.key pool) : Shield (Shaded) (K) := by
  intro i j edge out
  change Touch (Z).desk.shelf.M i j at edge
  change ParityGuard.Outside (Z).desk.s.g i j at out
  have mi := (Shelf.places (h.newSparse mk u0) edge).1
  by_cases center : (A).g.block i=B
  · have site := h.interiorTouch mk pay same u0 wall center edge out
    by_cases visit : q.key i∈keys q.key xs
    · exact .inl ((h.visitedAt mk same u0 lay run center visit).1.mpr site)
    have on := (h.slotAfter mk pay u0 mi).mpr center
    refine .inr ⟨(h.idleInside mk pay same u0 lay run mi on).mpr ⟨visit,site⟩,?_⟩
    intro x mx _ eq
    rw [h.poolInside mk pay same u0 mi on mx eq]
    exact site
  obtain ⟨x,hit,diff⟩ := h.exteriorTouch mk same u0 center edge out
  exact h.shieldOutside mk pay same u0 lay run mi center (h.shield _ _ hit diff)

#print axioms idleInside
#print axioms shieldOutside
#print axioms shieldAgain
end PortChart.Exit.Station
