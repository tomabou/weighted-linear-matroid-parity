import BoardLedgerAgain
/-!
Readout of the actual split chart. Only the two retired descriptors
are removed; old block identifiers and the new interval are disjoint.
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
local notation "Tag" => (remarks l D s.mark q pool children)
include same

theorem addressAfter (i : Nat) : (Z).desk.s.g.block i =
    if (A).g.block i=B then l.offset+q.key i else (A).g.block i := by
  rw [←same]
  exact Thread.status

omit [Field F] [DecidableEq F] [LE P] [DecidableLE P] in
theorem below (mi : i∈s.desk.shelf.axes) : (A).g.block i<l.offset := by
  rw [←same] at mi ⊢
  exact Desk.spareGt (List.mem_map_of_mem mi)

omit same in
theorem survives (on : i∈s.desk.shelf.axes)
    (out : ¬RebuildGeometry.slot h.board.w k i) :
    i∈(retired h.board k mk).w.panel :=
  clean (RebuildRetire.ext mk) (h.rowOrder.mem_iff.mp on)
    (fun e=>out (.inl e)) (fun e=>out (.inr e))

omit same in
include mk in
theorem oldOutside (diff : (A).g.block i≠B) :
    ¬RebuildGeometry.slot h.board.w k i := by
  intro slot
  have m : i=w.stalk k ∨ i=w.tip k := by
    change i=(w.link k).1 ∨ i=(w.link k).2 at slot
    unfold Books.stalk Books.tip
    split <;> grind
  rcases m with est|tip0
  · exact diff (congrArg (A).g.block est)
  subst i
  have loc := h.escrow.atKey mk (h.escrow.tipData mk).2
  exact diff (loc.symm.trans (h.escrow.stalk mk).2.1.symm)

include u0
omit same in
theorem hereAfter : i∈(Z).desk.shelf.axes ↔ i∈s.desk.shelf.axes ∧
    ¬RebuildGeometry.slot h.board.w k i := by
  rw [(u0.activePanel (p:=p) (xs:=xs) (q:=q) (pool:=pool)).mem_iff]
  constructor
  · intro mi
    obtain ⟨a,b⟩ := oldAway u0.br.toExt mi
    exact ⟨h.rowOrder.mem_iff.mpr (insidePanel u0.br.toExt mi),fun z=>z.elim a b⟩
  exact fun r=>h.survives mk r.1 r.2

include pay
omit same in
theorem slotAfter (mi : i∈(Z).desk.shelf.axes) :
    w.sets k i=true ↔ (A).g.block i=B := by
  obtain ⟨old,off⟩ := (h.hereAfter mk u0).mp mi
  rw [h.tagAll mk pay old]
  exact ⟨fun e=>e.1,fun e=>⟨e,fun eq=>off (eq.symm ▸ RebuildMove.budSlot _ _)⟩⟩

omit same in
omit u0 in
include mk in
theorem oldMark (mj : j∈w.cs.erase k) (inside : w.sets j i=true) :
    ¬RebuildGeometry.slot h.board.w k i := by
  obtain ⟨diff,before⟩ := h.escrow.unique.mem_erase_iff.mp mj
  intro bad
  have z := (h.escrow.marks _ _ (h.flag mk pay).1).2.2 _ before
  exact Bool.false_ne_true (z.symm.trans ((RebuildLimbs.sameSide (w:=h.board.w) before mk diff
    (RebuildMove.budSlot _ _) bad).trans inside))

omit same in
theorem scopeAfter (mj : j∈w.cs.erase k) (inside : w.sets j i=true) : i∈(Z).desk.shelf.axes :=
  (h.hereAfter mk u0).mpr ⟨h.escrow.loc.scope _ (List.mem_of_mem_erase mj) _ inside,
    h.oldMark mk pay mj inside⟩

#print axioms hereAfter
#print axioms scopeAfter
end PortChart.Exit.Station
