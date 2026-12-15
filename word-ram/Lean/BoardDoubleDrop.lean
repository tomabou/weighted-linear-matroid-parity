import BoardDoubleSteps
/-! Dropping a depleted cut preserves the inner and outer faces of every
surviving gate, including those already hidden in forward units. -/
namespace PortChart.Exit.Station
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
  RebuildGeometry RebuildLive RebuildRetire RebuildBorder RebuildGraftDual
  RebuildMachine RebuildBorderShape RebuildChildren BoardCalendar ParityBR ParitySenderCuts BoardWalk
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
variable {δ : Lex P} {x y : Nat} 
include h


variable (cab : Cabinet s w) (safe : Double s.desk.shelf w)
include cab safe
theorem gateBoth (mj : j∈w.cs) : RebuildGateGeometry.GateRule h.board.w h.board.M j := by
  refine ⟨(cab.kept _ mj).1,?_⟩
  intro i x edge interior
  have cut : i=w.tip j ∨ i=w.stalk j := by
    change i=(w.link j).1 ∨ i=(w.link j).2 at interior
    unfold Books.tip Books.stalk
    split <;> grind only
  rcases cut with rfl|rfl
  · cases on : w.sets j x with
    | true => exact .inl ((h.escrow.tipData mj).2.trans on.symm)
    | false => right;rw [h.tipWall cab mj edge on];exact RebuildMove.budSlot h.board.w j
  cases on : w.sets j x with
  | false => exact .inl ((h.escrow.stalk mj).2.2.trans on.symm)
  | true =>
    right
    rw [safe _ mj _ on edge]
    exact RebuildMove.tipSlot h.board.w j


include mk
theorem keptBoth (mj : j∈w.cs.erase k) :
    RebuildGateGeometry.GateRule h.board.w (retired h.board k mk).M j := by
  obtain ⟨diff,old⟩ := h.escrow.unique.mem_erase_iff.mp mj
  exact RebuildGateGeometry.transfer (w:=h.board.w) cab.top.lam mk old diff
    (h.gateBoth cab safe old) (fun i=>i∈(retired h.board k mk).w.panel)
    (fun _ axis => List.mem_append_right _ (slotEnd (w:=(retired h.board k mk).w) mj axis))
    (supported mk) (fun _ _ a b e => (RebuildGateMove.dropEffect mk (h.gateBoth cab safe mk) a b e).1)


theorem restoredDouble {a0 : ForestLine.Executable.Shelf F}
    (matrix : a0.M=(retired h.board k mk).M) : Double a0 (forgetKey w k) := by
  intro j mj i inside edge
  rw [matrix] at edge
  have old : j∈w.cs := List.mem_of_mem_erase mj
  have got := (h.keptBoth mk cab safe mj).2 _ _ edge (RebuildMove.budSlot h.board.w j)
  have on : w.sets j i=true := inside
  have off : w.sets j (w.stalk j)=false := (h.escrow.stalk old).2.2
  have slot := got.resolve_left (fun e=>Bool.false_ne_true (off.symm.trans (e.trans on)))
  change i=(w.link j).1 ∨ i=(w.link j).2 at slot
  change i=w.tip j
  have sep := (h.escrow.own _ old _ old).mpr rfl
  unfold Books.tip;split <;> grind

#print axioms keptBoth
#print axioms restoredDouble
end PortChart.Exit.Station
