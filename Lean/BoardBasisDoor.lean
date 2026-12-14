import BoardPlans
/-!
An actual entry gives the complete crossing data. Calling the 
canonical roster test on such an entry needs no separate assertion that
its contacted gate or crossing cell is on the active port list.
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
open PortController
variable {δ : Lex P} 
  (even : u.m%2=0) (routes : Nat→List Nat)
local notation "Next" => (w.tick s.desk s.mark δ)
local notation "Q" => (bookTiles L T Y key pool mate)
local notation "R" => (father s.desk D)
local notation "Prior" => (l.before (h.shiftBoard δ) δ)
local notation "Key" => (splitKey u w k)
local notation "Pack" => (splitPool u w k routes)
open RebuildGeometry (slot)

variable (v : Door h k L) (plan : KeyPlan h k key pool) (index : Nat)
  (cell0 : cell L T key index)
include h mk pay

include v in
theorem namedByWall (wall : Cover h k key pool) : labeled h k L key pool := by
  intro i mi part side
  obtain ⟨axis,inside⟩ := v.reach _ mi
  have exposed : (pool (key i)).site i := by
    have grant := wall i axis inside part.1
    rcases side with same|⟨j,_,sep,hit⟩
    · have live := h.armed.ready.live
      have send := (h.flag mk pay).2
      have prev := (h.returning mk pay).1
      have edge : Touch s.desk.shelf.M (R) Y := live.links _ _ send prev
      exact grant (R) (same.symm ▸ edge.symm) (.inr (.inl (Bool.eq_false_iff.mpr (by
        intro yes
        have place := (Shelf.places live.sparse edge).1
        have block := ((h.tagAll mk pay place).mp yes).1
        exact Nat.ne_of_lt (live.book.parent _ _ send prev).2.1
          (congrArg (A).depth block)))))
    exact grant j hit (sep.imp_right Or.inr)
  exact exposed.resolve_left part.2.2

omit pay in
theorem oldGate (mj : j∈w.cs.erase k) :
    w.stalk j≠D ∧ w.stalk j≠T ∧ w.tip j≠D ∧ w.tip j≠T := by
  obtain ⟨ne,old⟩ := h.escrow.unique.mem_erase_iff.mp mj
  have apart {x : Nat} := RebuildGateGeometry.notOwn (w:=h.board.w) (x:=x) mk old ne
  refine ⟨fun e=>apart (RebuildMove.budSlot _ j) ?_,
    fun e=>apart (RebuildMove.budSlot _ j) ?_,
    fun e=>apart (RebuildMove.tipSlot _ j) ?_,
    fun e=>apart (RebuildMove.tipSlot _ j) ?_⟩
  · change bud h.board.w j=D at e
    rw [e];exact RebuildMove.budSlot _ k
  · change bud h.board.w j=T at e
    rw [e];exact RebuildMove.tipSlot _ k
  · change tip h.board.w j=D at e
    rw [e];exact RebuildMove.budSlot _ k
  · change tip h.board.w j=T at e
    rw [e];exact RebuildMove.tipSlot _ k

omit pay in
theorem realGate (m : i∈ends (graph u)) : i≠D ∧ i≠T :=
  let unique := (List.nodup_append.mp h.board.w.labels).2.2 i m
  ⟨unique _ (slotEnd mk (RebuildMove.budSlot _ k)),
    unique _ (slotEnd mk (RebuildMove.tipSlot _ k))⟩

theorem atTip (mj : j∈w.cs.erase k) : w.sets j T=false := by
  obtain ⟨ne,old⟩ := h.escrow.unique.mem_erase_iff.mp mj
  have eq := Classical.byContradiction (fun no=>
    ne ((h.escrow.own _ old _ mk).mp no))
  have blank := (h.escrow.marks _ _ (h.flag mk pay).1).2.2 _ old
  change w.sets j (w.stalk k)=false at blank
  change w.sets j (w.tip k)=false
  unfold Books.stalk at blank
  unfold Books.tip
  split <;> grind

#print axioms namedByWall
#print axioms oldGate
#print axioms realGate
#print axioms atTip
end PortChart.Exit.Station
