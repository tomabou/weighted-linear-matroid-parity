import BoardBasesAgain
/-!
An unmarked occupied itinerary cell is always a complementary
pair. The contour entry is either its first or second endpoint.
-/
namespace BoardCalendar.Log
open Lean.Grind ParityPrice ParityCode ForestLine.Executable BoardWalk PortChart.Exit
variable {F P : Type} {z : Log F P} {q : Tiles} {pool names : Nat→Roster}
  {x y r m i : Nat}

theorem Booked.paired (v : z.Booked q pool r m x y)
    (unit : pool (q.key x)=Desk.pairRoster i)
    (left : z.desk.s.g.block i=z.desk.s.g.block x)
    (right : z.desk.s.g.block (ForestLine.mate i)=z.desk.s.g.block x) :
    (z.desk.dim names).s.g.role i = reverseRole ((z.desk.dim names).s.g.role (ForestLine.mate i)) := by
  have a := v.states _ left
  have b := v.states _ right
  rw [Desk.dimVisible (.inl a.2.2),Desk.dimVisible (.inl b.2.2)]
  have ne := (ForestLine.partner i).2
  have alt : z.desk.s.g.role i=.plus ↔ z.desk.s.g.role (ForestLine.mate i)≠.plus := by
    rw [ne_eq,a.1,b.1,unit]
    unfold Roster.send Desk.pairRoster
    simp only [List.mem_singleton]
    split <;> grind only
  have o := a.2.2
  have p := b.2.2
  cases j : z.desk.s.g.role i <;> cases l : z.desk.s.g.role (ForestLine.mate i) <;>
    simp only [reverseRole] <;> grind only

end BoardCalendar.Log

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

omit pay lay run in
theorem realAfter (m : line∈graph u) :
    line.1∈(Z).desk.shelf.axes ∧ line.2∈(Z).desk.shelf.axes := by
  have v := h.groundedAfter (p:=p) (q:=q) (xs:=xs) (pool:=pool) mk same u0
  exact ⟨Desk.realAxis (v.part.subset (bothEnds m).1),Desk.realAxis (v.part.subset (bothEnds m).2)⟩

include free in
omit lay run in
omit u0 in
theorem interiorSign (m : line∈graph u) (center : (A).g.block line.1=B) :
    (Z).desk.s.g.pos line.1=(Z).desk.s.g.pos line.2 := by
  rw [(h.stableSigns (p:=p) (r:=r) (pool:=pool) (q:=q) (xs:=xs) mk same).1]
  apply Classical.byContradiction
  intro diff
  have one := (h.escrow.toNetwork.single_iff h.armed.ready.table h.armed.ready.side m).mpr diff
  have none := free _ m one
  rw [center,(h.flag mk pay).1] at none
  contradiction

theorem oldTandem (m : line∈graph u) (away : (A).g.block line.1≠B)
    (empty : (Tag) ((Z).desk.s.g.block line.1)=none) :
    Tandem (Shaded) line.1 line.2 := by
  have ai := Desk.realAxis (h.armed.ready.table.part.mem_iff.mp (bothEnds m).1)
  have aj := Desk.realAxis (h.armed.ready.table.part.mem_iff.mp (bothEnds m).2)
  have other : (A).g.block line.2≠B := fun e=>away ((h.escrow.whole line m).trans e)
  obtain ⟨_,idx,_,_,_,parent,label⟩ := h.preserved mk same u0 lay run ai away
  rw [idx,label] at empty
  have old := h.plain.align _ m empty
  have pos := (h.stableSigns (p:=p) (r:=r) (pool:=pool) (q:=q) (xs:=xs) mk same).1
  have first := h.oldRole mk pay same u0 lay run ai away
  have last := h.oldRole mk pay same u0 lay run aj other
  have samePos : (Shaded).s.g.pos=(A).g.pos := pos
  have addr : (Shaded).s.g.block line.1=(A).g.block line.1 := idx
  have path : (Shaded).s.prev ((A).g.block line.1)=_ := parent
  rw [Tandem,samePos,first,last,addr,path]
  rcases old with ⟨eq,role,start⟩|⟨diff,x,y,z,nil⟩
  · exact .inl ⟨eq,role,start.imp_left (fun ne e=>ne (Option.map_eq_none_iff.mp e))⟩
  exact .inr ⟨diff,x,y,by rw [z];rfl,h.silentAgain mk u0 nil⟩

#print axioms Log.Booked.paired
#print axioms interiorSign
#print axioms oldTandem
end PortChart.Exit.Station
