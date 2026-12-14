import BoardCellPairs
/-!
Every real split is still a root, every root is still unmarked,
and every newly exposed bare line has the correct polarity.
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

include free c canon top even layout
theorem innerTandem (m : line∈graph u) (center : (A).g.block line.1=B)
    (empty : (Tag) ((Z).desk.s.g.block line.1)=none) :
    Tandem (Shaded) line.1 line.2 := by
  obtain ⟨mi,mj⟩ := h.realAfter (p:=p) (q:=q) (xs:=xs) (pool:=pool) mk same u0 m
  have on := (h.slotAfter mk pay u0 mi).mpr center
  have null := h.nullCell mk pay same u0 c mi on empty
  rw [canon] at null
  obtain ⟨z,_,eq,unit,both⟩ := h.bareInside mk pay same u0 top even routes mi on null canon
  have real : line=ParityCode.pair (line.1/2) := by
    obtain ⟨j,rfl⟩ := PortPivot.aligned even line m
    exact congrArg ParityCode.pair (show j=2*j/2 by omega)
  have next : line.2=ForestLine.mate line.1 := by
    obtain ⟨j,rfl⟩ := PortPivot.aligned even line m
    change 2*j+1=ForestLine.mate (2*j)
    unfold ForestLine.mate;omega
  have zl := eq.trans real.symm
  rw [zl] at both unit
  have idx := (both _ mj).mpr (.inr rfl)
  have live : pool (q.key line.1)=Desk.pairRoster line.1 := by rw [layout,canon];exact unit
  refine .inl ⟨h.interiorSign (p:=p) (r:=r) (pool:=pool) (q:=q) (xs:=xs)
    mk pay same free m center,?_⟩
  by_cases visit : q.key line.1∈keys q.key xs
  · obtain ⟨x,y,a,n,book,loc,bl,_⟩ := h.visited mk same u0 lay run center visit
    rw [←loc] at live
    rw [next] at idx
    have rel := book.paired (names:=(K)) live bl (idx.trans bl)
    refine ⟨?_,.inl ?_⟩
    · rw [next];exact rel
    change (Z).desk.s.prev ((Z).desk.s.g.block line.1)≠none
    rw [bl,book.parent];simp
  have first := (h.idleInside mk pay same u0 lay run mi on).mpr
    ⟨visit,by rw [live];exact .inl rfl⟩
  have addr := (h.insideIndex mk pay same u0 (j:=q.key line.1) mi).mpr ⟨on,rfl⟩
  have last := (h.insideIndex mk pay same u0 mj).mp (idx.trans addr)
  have second := (h.idleInside mk pay same u0 lay run mj last.1).mpr (by
    rw [last.2,live]
    exact ⟨visit,.inr (List.mem_singleton.mpr next)⟩)
  exact ⟨by rw [first,second];rfl,.inr first⟩

include v in
theorem plainAgain : Plain u (Shaded) (Tag) := by
  refine ⟨fun _ send root=>h.rootAgain mk same u0 lay run v (Desk.dimPlus.mp send) root,?_,?_⟩
  · intro i mi empty
    exact h.tinyAgain mk pay same u0 lay run top even canon c
      (show i∈(Z).desk.shelf.axes from mi) empty
  intro z m empty
  by_cases center : (A).g.block z.1=B
  · exact h.innerTandem mk pay same u0 lay run top even routes canon c free layout m center empty
  exact h.oldTandem mk pay same u0 lay run m center empty

#print axioms innerTandem
#print axioms plainAgain
end PortChart.Exit.Station
