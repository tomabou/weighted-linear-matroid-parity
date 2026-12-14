import BoardAtlasCore
/-!
After erasing the selected cut, maximal descendants are identified by
the actual survivor list, not an externally selected child partition.
The top link of each such group remains inside the old releasing set.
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
open SinglePortStart ParityPad PortController PortEvent ParityMachine ParityRectRun
local notation "Rest" => (forgetKey w k)
include h mk pay same u0


def splitKey (u : Input F P) (w : Books P) (k : Nat) :=
  Reopen.block u (forgetKey w k)

def splitPool (u : Input F P) (w : Books P) (k : Nat) (routes : Nat → List Nat) (j : Nat) :=
  if j < grand u then Desk.pairRoster (2*j)
  else Reopen.roster (forgetKey w k) routes (j-grand u)

omit h mk pay same u0 [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem splitPoolAt {routes : Nat→List Nat} :
    splitPool u w k routes (grand u+j) = ⟨w.stalk j,routes j⟩ := by
  unfold splitPool
  rw [ite_eq_right (by omega),Nat.add_sub_cancel_left]
  rfl

omit pay in
theorem shellAfter (top : Topology w) :
    Reopen.Shell u (Z).desk.shelf (Rest) :=
  ⟨h.groundedAfter mk same u0,h.newLayout mk,orderedAfter k top,
   fun _ m _ n=>h.escrow.own _ (List.mem_of_mem_erase m) _ (List.mem_of_mem_erase n),
   fun _ m=>h.escrow.real _ (List.mem_of_mem_erase m)⟩

omit same u0 mk pay in
theorem cabinAt (mj : j∈w.cs.erase k) (on : Reopen.cabin (Rest) j i=true) :
    (A).g.block i=(A).g.block (w.link j).1 := by
  have old := List.mem_of_mem_erase mj
  rcases Reopen.cabin_iff.mp on with hit|e
  · exact (h.escrow.atKey old hit).symm
  rw [e];exact (h.escrow.stalk old).2.1

omit same in
theorem cabinIn (mj : j∈w.cs.erase k)
    (on : Reopen.cabin (Rest) j i=true) (mi : w.sets k i=true)
    (axis : d∈(Z).desk.shelf.axes) (here : Reopen.cabin (Rest) j d=true) :
    w.sets k d=true := by
  have live := h.escrow.loc.scope _ mk _ mi
  rw [h.slotAfter mk pay u0 axis,h.cabinAt mj here,←h.cabinAt mj on]
  exact ((h.tagAll mk pay live).mp mi).1

#print axioms splitPoolAt
#print axioms shellAfter
#print axioms cabinIn
end PortChart.Exit.Station
