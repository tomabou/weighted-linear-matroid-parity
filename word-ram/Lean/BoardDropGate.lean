import BoardArmRead
import RebuildGateMove
/-!
# Only locally guarded buds are required

Tip isolation and bud isolation combine to a two-sided GateRule at
any key in a dormant or reverse-oriented top block, including a
strictly nested key. Old paid forward gates are not required to
satisfy the stronger property.
-/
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

theorem tipWall (cab : Cabinet s w) (mj : j∈w.cs) (edge : Touch s.desk.shelf.M (w.tip j) x)
    (out : w.sets j x=false) : x=w.stalk j := by
  have v := h.armed.ready.live.sparse
  have p := cab.kept j mj
  have row := (v.2 _ _ p.1).1
  have col := (v.2 _ _ p.1).2
  unfold Books.tip at edge
  unfold Books.stalk
  split at p
  next use =>
    rw [ite_eq_left use] at edge ⊢
    exact p.2 _ out (edge.resolve_right (fun q=> Shelf.noCross v row (v.2 _ _ q).2))
  next use =>
    rw [ite_eq_right use] at edge ⊢
    exact p.2 _ out (edge.resolve_left (fun q=> Shelf.noCross v (v.2 _ _ q).1 col))

theorem spareGate (cab : Cabinet s w) (vault : Reserve s.desk s.mark w)
    (mj : j∈w.cs) (claim : s.mark ((A).g.block (w.link j).1)=some d)
    (active : (A).g.role d≠.minus) :
    RebuildGateGeometry.GateRule h.board.w h.board.M j := by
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
    rw [vault _ mj _ claim active _ on edge]
    exact RebuildMove.tipSlot h.board.w j

include mk
theorem spareAfter (cab : Cabinet s w) (vault : Reserve s.desk s.mark w)
    (guard : RebuildGateGeometry.GateRule h.board.w h.board.M k)
    (mj : j∈w.cs.erase k) (claim : s.mark ((A).g.block (w.link j).1)=some d)
    (active : (A).g.role d≠.minus) :
    RebuildGateGeometry.GateRule h.board.w (retired h.board k mk).M j := by
  obtain ⟨diff,old⟩ := h.escrow.unique.mem_erase_iff.mp mj
  exact RebuildGateGeometry.transfer (w:=h.board.w) cab.top.lam mk old diff
    (h.spareGate cab vault old claim active) (fun i=>i∈(retired h.board k mk).w.panel)
    (fun _ axis => List.mem_append_right _ (slotEnd (w:=(retired h.board k mk).w) mj axis))
    (supported mk) (fun _ _ a b e => (RebuildGateMove.dropEffect mk guard a b e).1)

#print axioms spareGate
#print axioms spareAfter
end PortChart.Exit.Station
