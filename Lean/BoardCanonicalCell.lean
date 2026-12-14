import BoardCanonical
/-!
# Every unmarked constituent is actually a real pair

In particular, an occupied head cannot be mistaken for an unmarked
pair, even when that head's own price is currently zero.
-/
namespace PortChart.Exit.Reopen.Shell
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
variable {F P : Type} [Field F] [DecidableEq F]
  {u : Input F P} {i j k l r t b d : Nat}
  {g : ForestLine.Executable.Shelf F} {w : Books P}
variable (v : Shell u g w) (even : u.m%2=0)
include v even

theorem byPair (h : i/2<grand u) (eq : j/2=i/2) : headKey w j=headKey w i := by
  have hh := realGate v (u:=u) (e:=pair (i/2)) (PortLaunch.fullPair even h)
  change headKey w (2*(i/2))=headKey w (2*(i/2)+1) at hh
  have a : j=2*(i/2) ∨ j=2*(i/2)+1 := by omega
  have b : i=2*(i/2) ∨ i=2*(i/2)+1 := by omega
  grind only

theorem cell (free : headKey w i=none) (h : i/2<grand u) (j : Nat) :
    block u w j=block u w i ↔ j/2=i/2 := by
  constructor
  · rw [block,block,free]
    cases headKey w j with
    | none => exact fun e=>e
    | some l => change grand u+l=i/2 → _;omega
  intro eq
  rw [block,block,byPair v even h eq,eq]

end PortChart.Exit.Reopen.Shell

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
open PortController
local notation "Rest" => (forgetKey w k)
local notation "Key" => (splitKey u w k)
local notation "New" => (splitPool u w k)
variable (top : Topology w) (even : u.m%2=0)
  (routes : Nat→List Nat)
include h mk pay same u0 top


omit even in
theorem headPresent (_mi : i∈(Z).desk.shelf.axes) (on : w.sets k i=true)
    (head : Reopen.headKey (Rest) i=some j) : occupied w k (Key) ((Key) i)=true := by
  have v := h.shellAfter (q:=q) (pool:=pool) (xs:=xs) (p:=p) mk same u0 top
  obtain ⟨mj,cell⟩ := v.headKey_iff.mp head
  have d : (w.link j).1∈(Z).desk.shelf.axes :=
    List.mem_append_left _ (List.mem_append_right _ (v.endsOf mj.1).1)
  have active := (v.gateSide mj.1).1
  exact occupiedAt.mpr ⟨j,mj.1,h.cabinIn mk pay u0 mj.1 cell on d active,
    v.sameBlock mj.1 active cell⟩

include even
theorem plainHead (mi : i∈(Z).desk.shelf.axes) (on : w.sets k i=true)
    (empty : occupied w k (Key) ((Key) i)=false) :
    (Key) i = i/2 ∧ i/2<grand u ∧ ∀ j, (Key) j=(Key) i ↔ j/2=i/2 := by
  have v := h.shellAfter (q:=q) (pool:=pool) (xs:=xs) (p:=p) mk same u0 top
  have free : Reopen.headKey (Rest) i=none := by
    cases edge : Reopen.headKey (Rest) i with
    | none => rfl
    | some j =>
      have seen := h.headPresent mk pay same u0 top mi on edge
      exact False.elim (Bool.false_ne_true (empty.symm.trans seen))
  have small := v.freeBound even mi free
  refine ⟨?_,small,v.cell even free small⟩
  rw [splitKey,Reopen.block,free]

theorem bareInside (mi : i∈(Z).desk.shelf.axes) (on : w.sets k i=true)
    (empty : occupied w k (Key) ((Key) i)=false)
    (active : q.key=(Key)) :
    ∃ e∈graph u, e=ParityCode.pair (i/2) ∧
      (New) routes ((Key) i)=Desk.pairRoster e.1 ∧
      ∀ y∈(Z).desk.shelf.axes, (Z).desk.s.g.block y=(Z).desk.s.g.block i ↔
        y=e.1 ∨ y=e.2 := by
  obtain ⟨id,lt,cell⟩ := h.plainHead mk pay same u0 top even mi on empty
  refine ⟨_,PortLaunch.fullPair even lt,rfl,?_,?_⟩
  · rw [splitPool,id,ite_eq_left lt]
    rfl
  intro y my
  have index := (h.insideIndex mk pay same u0 (j:=q.key i) mi).mpr ⟨on,rfl⟩
  rw [index,h.insideIndex mk pay same u0 my,active,cell]
  change w.sets k y=true ∧ y/2=i/2 ↔ y=2*(i/2) ∨ y=2*(i/2)+1
  have eq := h.escrow.real _ mk _ (PortLaunch.fullPair even lt)
  change w.sets k (2*(i/2))=w.sets k (2*(i/2)+1) at eq
  have mem : i=2*(i/2) ∨ i=2*(i/2)+1 := by omega
  constructor
  · intro z;omega
  rintro (rfl|rfl) <;> exact ⟨by grind only,by omega⟩

#print axioms headPresent
#print axioms plainHead
#print axioms bareInside
end PortChart.Exit.Station
