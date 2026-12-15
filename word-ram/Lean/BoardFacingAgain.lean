import BoardProfileAgain
/-! A post-split sender can be tested for unary swing or scrub from
its stored mark and gate. No post-hoc reorientation is supplied. -/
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

include v
omit pay v in
theorem hadParent (mi : i∈(Z).desk.shelf.axes) (away : (A).g.block i≠B)
    (si : (Z).desk.s.g.role i=.plus)
    (pa : (Z).desk.s.prev ((Z).desk.s.g.block i)=some y) :
    (A).g.role i=.plus ∧ ∃ x,(A).prev ((A).g.block i)=some x := by
  obtain ⟨_,idx,role,_,_,parent,_⟩ := h.preserved mk same u0 lay run
    ((h.hereAfter mk u0).mp mi).1 away
  refine ⟨role.symm.trans si,?_⟩
  rw [idx,parent] at pa
  cases prior : (A).prev ((A).g.block i) with
  | none => rw [prior] at pa;contradiction
  | some z => exact ⟨z,rfl⟩

include family in
theorem insideFacing (mi : i∈(Z).desk.shelf.axes) (on : w.sets k i=true)
    (si : (Z).desk.s.g.role i=.plus)
    (pa : (Z).desk.s.prev ((Z).desk.s.g.block i)=some y)
    (label : (Tag) ((Z).desk.s.g.block i)=some d) :
    (Z).desk.s.entry i=d ∨ (d=i ∧ (Z).desk.s.ReverseAt sc i) := by
  have center := (h.slotAfter mk pay u0 mi).mp on
  have seen : q.key i∈keys q.key xs := by
    apply Classical.byContradiction
    intro miss
    have wait := (h.dormant mk same u0 lay run center miss).1
    rw [si] at wait;contradiction
  obtain ⟨x,z,root,lev,book,eq,idx,_⟩ := h.visited mk same u0 lay run center seen
  have gate : (Z).desk.s.entry i=x := by rw [Book.entry,idx,book.input]
  rw [gate]
  have name := h.markedStem mk pay same u0 mi on label
  rw [←eq] at name
  rw [name]
  by_cases enter : x=(pool (q.key x)).stem
  · exact .inl enter
  right
  have cand := (v.book.entrance si pa).1
  rw [idx,book.input] at cand
  have live := (book.states _ rfl).2.1.mp cand
  have ready := h.childRoster mk pay same u0 family mi on
  rw [idx,←eq] at ready
  exact book.reversed live enter ready si idx

include family c top even canon in
theorem facingAgain : (Z).desk.Facing sc (Tag) := by
  intro i y si pa
  have mi := v.bound _ (v.book.candidate si)
  by_cases center : (A).g.block i=B
  · have on := (h.slotAfter mk pay u0 mi).mpr center
    cases label : (Tag) ((Z).desk.s.g.block i) with
    | none => exact h.loneCell mk pay same u0 top even canon c mi on label
    | some d =>
      exact ⟨h.accessBud mk pay same u0 c label,
        h.insideFacing mk pay same u0 lay run family v mi on si pa label⟩
  obtain ⟨prior,x,parent⟩ := h.hadParent mk same u0 lay run mi center si pa
  have old := h.armed.ready.active _ _ prior parent
  obtain ⟨_,idx,_,_,gate,_,label⟩ := h.preserved mk same u0 lay run
    ((h.hereAfter mk u0).mp mi).1 center
  rw [idx,label]
  cases tag : s.mark ((A).g.block i) with
  | none =>
    rw [tag] at old
    exact h.oldLone mk same u0 mi center old
  | some d =>
    rw [tag] at old
    refine ⟨h.accessBud mk pay same u0 c (label.trans tag),?_⟩
    rcases old.2 with entry|⟨id,rev⟩
    · left
      rw [Book.entry,idx,gate];exact entry
    exact .inr ⟨id,h.outerReverse mk same u0 lay run v mi center pa rev⟩

#print axioms insideFacing
#print axioms facingAgain
end PortChart.Exit.Station
