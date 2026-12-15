import BoardReversedCells
/-!
Preservation of an active exterior orientation, including
reversed normal units, under reparenting.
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

omit pay in
include v in
theorem outerStatus (mi : i∈(Z).desk.shelf.axes) (away : (A).g.block i≠B) (j : Nat) :
    ((Z).desk.s.At ((Z).desk.s.g.block i) j ↔ (A).At ((A).g.block i) j) ∧
    ((Z).desk.s.Exposed ((Z).desk.s.g.block i) j ↔ (A).Exposed ((A).g.block i) j) := by
  have ai := ((h.hereAfter mk u0).mp mi).1
  have idx := (h.preserved mk same u0 lay run ai away).2.1
  have side := h.outsideIndex (i:=j) (q:=q) (pool:=pool) (xs:=xs)
    (p:=p) (r:=r) mk same (below same ai) away
  rw [idx]
  by_cases eq : (A).g.block j=(A).g.block i
  · have off : (A).g.block j≠B := fun e=>away (eq.symm.trans e)
    have addr := side.mpr eq
    by_cases live : j∈s.desk.shelf.axes
    · have old := h.preserved mk same u0 lay run live off
      rw [Book.At,Book.At,Book.Exposed,Book.Exposed,addr,eq,old.2.2.1,old.2.2.2.1]
      exact ⟨Iff.rfl,Iff.rfl⟩
    have loss : j∉(Z).desk.shelf.axes := fun e=>live ((h.hereAfter mk u0).mp e).1
    have sender : (Z).desk.s.g.role j≠.plus := fun e=>loss (v.bound j (v.book.candidate e))
    have old : (A).g.role j≠.plus := fun e=>live (h.armed.ready.live.live e)
    have cand : (Z).desk.s.candidate j≠true := fun e=>loss (v.bound j e)
    have prior : (A).candidate j≠true := fun e=>live (h.armed.ready.live.bound j e)
    simp only [Book.At,Book.Exposed,sender,old,cand,prior,Bool.false_eq_true,false_and,iff_self,and_self]
  have diff : (Z).desk.s.g.block j≠(A).g.block i := fun e=>eq (side.mp e)
  simp only [Book.At,Book.Exposed,diff,eq,and_false,iff_self,and_self]

omit pay in
include v in
theorem outerReverse (mi : i∈(Z).desk.shelf.axes) (away : (A).g.block i≠B)
    (pa : (Z).desk.s.prev ((Z).desk.s.g.block i)=some y) (old : (A).ReverseAt sc i) :
    (Z).desk.s.ReverseAt sc i := by
  have ai := ((h.hereAfter mk u0).mp mi).1
  obtain ⟨_,idx,_,_,gate,_⟩ := h.preserved mk same u0 lay run ai away
  have status := h.outerStatus mk same u0 lay run v mi away
  have sign := h.stableSigns (p:=p) (r:=r) (pool:=pool) (q:=q) (xs:=xs) mk same
  refine old.reassigned sign.2.1 sign.2.2 ?_ ?_ (fun j=>(status j).1)
    (fun j=>(status j).2) (by rw [pa];simp) ?_
  · rw [Thread.heights (b:=h.board) (m:=mk),←same];rfl
  · rw [idx]
    exact h.keepOwner mk same away
  rw [idx];exact gate

#print axioms outerStatus
#print axioms outerReverse
end PortChart.Exit.Station
