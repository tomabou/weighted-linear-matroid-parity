import BoardRerootTable
/-!
# Pulling every exposed Schur incidence back to the old board

Exterior coordinates inherit contacts with either their old partner
or the retiring bud. Interior coordinates inherit either an old
off-constituent contact or one of the two eliminated gate incidences.
Only the old roster's cover of these incidences is used.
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
include h mk same u0


def Cover (h : Station sc u s w) (k : Nat) (key : Nat→Nat) (pool : Nat→Roster) :=
  ∀ i∈h.board.w.panel, w.sets k i=true → i≠tip h.board.w k →
  ∀ j, Touch h.board.M i j →
    (j=tip h.board.w k ∨ w.sets k j=false ∨ key j≠key i) → (pool (key i)).site i

theorem exteriorTouch (away : (A).g.block i≠B)
    (edge : Touch (Z).desk.shelf.M i j) (out : ParityGuard.Outside (Z).desk.s.g i j) :
    ∃ x,Touch s.desk.shelf.M i x ∧ ParityGuard.Outside (A).g i x := by
  rw [Thread.matrix (s:=l) (b:=h.board) (m:=mk) (δ:=δ) (q:=q) (pool:=pool) (r:=r) (p:=p) (xs:=xs)] at edge
  by_cases old : Touch h.board.M i j
  · refine ⟨j,old,?_⟩
    intro eq
    have other : (A).g.block j≠B := fun y=>away (eq.trans y)
    apply out
    rw [h.addressAfter (q:=q) (pool:=pool) (xs:=xs) (p:=p) (r:=r) mk same,
      h.addressAfter (q:=q) (pool:=pool) (xs:=xs) (p:=p) (r:=r) mk same,
      ite_eq_right away,ite_eq_right other,eq]
  refine ⟨D,?_,away⟩
  rw [←same] at away
  exact (u0.priced.byBud away edge old).1

include pay in
theorem interiorTouch (wall : Cover h k q.key pool) (inside : (A).g.block i=B)
    (edge : Touch (Z).desk.shelf.M i j) (out : ParityGuard.Outside (Z).desk.s.g i j) :
    (pool (q.key i)).site i := by
  obtain ⟨mi,mj⟩ := Shelf.places (h.newSparse mk u0) edge
  obtain ⟨ai,ni⟩ := (h.hereAfter mk u0).mp mi
  have on := (h.slotAfter mk pay u0 mi).mpr inside
  have diff : i≠T := fun e=>ni (e.symm ▸ RebuildMove.tipSlot _ _)
  have call := wall i (h.rowOrder.mem_iff.mp ai) on diff
  rw [Thread.matrix (s:=l) (b:=h.board) (m:=mk) (δ:=δ) (q:=q) (pool:=pool) (r:=r) (p:=p) (xs:=xs)] at edge
  by_cases old : Touch h.board.M i j
  · apply call j old
    by_cases off : w.sets k j=false
    · exact .inr (.inl off)
    have yes := (h.slotAfter mk pay u0 mj).mp (by cases v : w.sets k j <;> grind)
    refine .inr (.inr ?_)
    intro eq
    apply out
    rw [h.addressAfter (q:=q) (pool:=pool) (xs:=xs) (p:=p) (r:=r) mk same,
      h.addressAfter (q:=q) (pool:=pool) (xs:=xs) (p:=p) (r:=r) mk same,
      ite_eq_left inside,ite_eq_left yes,eq]
  rcases u0.priced.addition edge old with left|right
  · exact call D left.1 (.inr (.inl (RebuildMove.sides (w:=h.board.w) mk).2))
  exact call T right.2.symm (.inl rfl)

#print axioms exteriorTouch
#print axioms interiorTouch
end PortChart.Exit.Station
