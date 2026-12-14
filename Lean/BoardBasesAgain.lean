import BoardFacingAgain
/-!
Release cannot create a split line, a new root or a new non-dummy
edge from a silent point. These facts use the actual Schur matrix
and old source classification, not a post hoc safety test.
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

omit pay same lay run in
theorem silentAgain (quiet : Silent s.desk i) : Silent (Z).desk i := by
  intro j hit
  rw [Thread.matrix (b:=h.board) (m:=mk)] at hit
  rcases u0.priced.addition hit (quiet j) with z|z
  · exact quiet D z.1
  exact quiet T z.2.symm

include free in
theorem freeAgain : Free u (Shaded) (Tag) := by
  intro line m one
  have axis := Desk.realAxis (h.armed.ready.table.part.mem_iff.mp (bothEnds m).1)
  change ParityDefect.single (Z).desk.shelf.B line=true at one
  rw [(h.originFields (p:=p) (q:=q) (xs:=xs) (pool:=pool) (r:=r) mk same).1] at one
  have tag := free _ m one
  have away : (A).g.block line.1≠B := by
    intro eq
    rw [eq,(h.flag mk pay).1] at tag
    contradiction
  obtain ⟨_,idx,_,_,_,_,key⟩ := h.preserved mk same u0 lay run axis away
  change (Tag) ((Z).desk.s.g.block line.1)=none
  rw [idx,key,tag]

omit pay in
include v in
theorem rootAgain (send : (Z).desk.s.g.role i=.plus)
    (root : (Z).desk.s.prev ((Z).desk.s.g.block i)=none) :
    (Tag) ((Z).desk.s.g.block i)=none := by
  have mi := v.bound _ (v.book.candidate send)
  by_cases center : (A).g.block i=B
  · by_cases meet : q.key i∈keys q.key xs
    · obtain ⟨x,y,a,n,book,_,idx,_⟩ := h.visited mk same u0 lay run center meet
      rw [idx,book.parent] at root
      contradiction
    rw [(h.dormant mk same u0 lay run center meet).1] at send;contradiction
  obtain ⟨_,idx,role,_,_,parent,label⟩ := h.preserved mk same u0 lay run
    ((h.hereAfter mk u0).mp mi).1 center
  rw [idx,label]
  apply h.plain.root _ (role.symm.trans send)
  rw [idx,parent] at root
  exact Option.map_eq_none_iff.mp root

include top even canon c in
theorem tinyAgain (mi : i∈(Z).desk.shelf.axes)
    (empty : (Tag) ((Z).desk.s.g.block i)=none) :
    ∃ z∈graph u, ∀ j∈(Z).desk.shelf.axes, (Z).desk.s.g.block j=(Z).desk.s.g.block i ↔
      j=z.1 ∨ j=z.2 := by
  by_cases center : (A).g.block i=B
  · have on := (h.slotAfter mk pay u0 mi).mpr center
    have null := h.nullCell mk pay same u0 c mi on empty
    rw [canon] at null
    obtain ⟨z,mz,_,_,both⟩ := h.bareInside mk pay same u0 top even (fun _=>[]) mi on null canon
    exact ⟨z,mz,both⟩
  have ai := ((h.hereAfter mk u0).mp mi).1
  obtain ⟨_,idx,_,_,_,_,label⟩ := h.preserved mk same u0 lay run ai center
  rw [idx,label] at empty
  obtain ⟨z,mz,both⟩ := h.plain.tiny _ ai empty
  refine ⟨z,mz,?_⟩
  intro j mj
  rw [idx,h.outsideIndex (q:=q) (pool:=pool) (xs:=xs) (p:=p) (r:=r)
    mk same (below same ai) center]
  exact both _ ((h.hereAfter mk u0).mp mj).1

#print axioms silentAgain
#print axioms freeAgain
#print axioms rootAgain
#print axioms tinyAgain
end PortChart.Exit.Station
