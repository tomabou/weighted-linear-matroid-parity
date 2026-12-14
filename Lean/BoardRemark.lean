import BoardBlockRates
/-!
The current roster is indexed by a parent's offset. Old exterior
headers are retained, the retired name is cleared, and freshly
exposed names are in the disjoint offset interval.
-/
namespace PortChart.Exit.Station
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
  RebuildGeometry RebuildLive RebuildRetire RebuildBorder RebuildGraftDual
  RebuildMachine BoardCalendar ParityBR ParitySenderCuts BoardWalk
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

def remarks (l : Log F P) (d : Nat) (old : Nat→Option Nat)
    (q : Tiles) (pool : Nat→Roster) (children : Nat→Bool) (index : Nat) : Option Nat :=
  let center := l.desk.s.g.block d
  if index<l.offset then if index=center then none else old index
  else
    let name := index-l.offset
    let stem := (pool name).stem
    if children name && decide (l.desk.s.g.block stem=center ∧ q.key stem=name)
    then some stem else none

local notation "Tag" => (remarks l D s.mark q pool children)
include same u0 lay run

omit same in
theorem remarked (i : Nat) (axis : i∈l.desk.shelf.axes)
    (out : l.desk.s.g.block i≠l.desk.s.g.block D) :
    (Z).desk.s.g.role i=l.desk.s.g.role i ∧
    (Tag) ((Z).desk.s.g.block i)=s.mark (l.desk.s.g.block i) := by
  obtain ⟨b,v,_⟩ := u0.original lay run axis out
  have lt : l.desk.s.g.block i < l.offset := Desk.spareGt (List.mem_map_of_mem axis)
  rw [b,remarks,ite_eq_left lt,ite_eq_right out]
  exact ⟨v,rfl⟩

theorem view : SplitView h k mk (Z).desk (Tag) := by
  refine ⟨Thread.matrix,?_⟩
  intro i mi out
  rw [←same] at mi out ⊢
  exact h.remarked mk u0 lay run i mi out

theorem reguard (cab : Cabinet s w) (vault : Reserve s.desk s.mark w)
    (paid : w.falling s.desk s.mark k = true) :
    Reserve (Z).desk (Tag) (forgetKey w k) ∧ ProtectedLinks (Z).desk (forgetKey w k) := by
  have split := h.view (children:=children) mk same u0 lay run
  exact ⟨h.reserveAfter mk paid cab vault split,h.protectedAfter mk paid cab split⟩

#print axioms remarks
#print axioms view
#print axioms reguard
end PortChart.Exit.Station
