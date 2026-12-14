import BoardVacantAgain
/-!
Marks on surviving cells are exactly their residual top stem.
A vacant cell is a real, normalized pair, including at former
unmarked exterior addresses.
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


omit lay run in
theorem markedStem (mi : i∈(Z).desk.shelf.axes) (on : w.sets k i=true)
    (label : (Tag) ((Z).desk.s.g.block i)=some d) :
    d=(pool (q.key i)).stem := by
  have a := (h.insideIndex mk pay same u0 (j:=q.key i) mi).mpr ⟨on,rfl⟩
  rw [a] at label
  rcases h.readName same label with ⟨bad,_⟩|⟨j,jj,_,stem⟩
  · omega
  exact (Nat.add_left_cancel jj).symm ▸ stem.symm

omit lay run in
include c in
theorem accessBud (label : (Tag) i=some d) : (Z).desk.spareBud d := by
  obtain ⟨z,mz,slot,_⟩ := h.splitTop (q:=q) (pool:=pool) (xs:=xs) (p:=p)
    mk pay same u0 c label
  have ym : w.link z∈(forgetKey w k).ds := List.mem_map_of_mem mz
  have shape := h.newLayout (l:=l) (δ:=δ) (p:=p) (q:=q) (xs:=xs) (pool:=pool) (r:=r) mk
  rw [Desk.spareBud,shape.1,shape.2]
  rcases slot with rfl|rfl
  · exact .inl (List.mem_map_of_mem ym)
  exact .inr (List.mem_map_of_mem ym)

omit pay lay run in
theorem oldLone (mi : i∈(Z).desk.shelf.axes) (away : (A).g.block i≠B)
    (prior : s.desk.Lone ((A).g.block i)) : (Z).desk.Lone ((A).g.block i) := by
  obtain ⟨x,mx,mm,whole⟩ := prior
  have base := h.originFields (p:=p) (q:=q) (xs:=xs) (pool:=pool) (r:=r) mk same
  have a := (h.hereAfter mk u0).mp mi
  refine ⟨x,by rw [base.1,base.2];exact mx,by rw [base.1,base.2];exact mm,?_⟩
  intro y my
  rw [h.outsideIndex (q:=q) (pool:=pool) (xs:=xs) (p:=p) (r:=r) mk same (below same a.1) away]
  exact whole _ ((h.hereAfter mk u0).mp my).1

omit lay run in
include c in
theorem nullCell (mi : i∈(Z).desk.shelf.axes) (on : w.sets k i=true)
    (empty : (Tag) ((Z).desk.s.g.block i)=none) :
    occupied w k q.key (q.key i)=false := by
  apply Bool.eq_false_iff.mpr
  intro present
  rw [(h.insideIndex mk pay same u0 (j:=q.key i) mi).mpr ⟨on,rfl⟩,
    h.readHead mk pay same c present] at empty
  contradiction

omit lay run in
include c canon top even in
theorem loneCell (mi : i∈(Z).desk.shelf.axes) (on : w.sets k i=true)
    (empty : (Tag) ((Z).desk.s.g.block i)=none) :
    (Z).desk.Lone ((Z).desk.s.g.block i) := by
  have null := h.nullCell mk pay same u0 c mi on empty
  rw [canon] at null
  obtain ⟨z,mz,rfl,_,both⟩ := h.bareInside mk pay same u0 top even (fun _=>[]) mi on null canon
  obtain ⟨one,two⟩ := bothEnds mz
  have b := h.groundedAfter (p:=p) (q:=q) (xs:=xs) (pool:=pool) mk same u0
  have right : ForestLine.mate (ParityCode.pair (i/2)).1=(ParityCode.pair (i/2)).2 := by
    change ForestLine.mate (2*(i/2))=2*(i/2)+1
    unfold ForestLine.mate;omega
  refine ⟨_,b.part.subset one,by rw [right];exact b.part.subset two,?_⟩
  intro y my
  rw [right]
  exact both _ my

#print axioms accessBud
#print axioms oldLone
#print axioms loneCell
end PortChart.Exit.Station
