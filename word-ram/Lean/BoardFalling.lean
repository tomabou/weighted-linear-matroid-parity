import BoardFromChart
/-!
# Reading the negative unit from the normalized cap slot

The paid mark, sender, gate, parent and the uniqueness of the sender are
derived from the executable falling test. Exterior coverage uses Shield;
only the tip isolation half of Cabinet is required.
-/
namespace PortChart.Exit.Station
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
  RebuildGeometry RebuildLive RebuildRetire RebuildBorder RebuildGraftDual
  RebuildMachine BoardCalendar
open RebuildMove (bud tip)
open ForestLine (Touch)
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {s : Frontline F P} {w : Books P}
  {i j k g r e p t d : Nat} {l : Log F P}
  (h : Station sc u s w) (mk : k∈w.cs) (pay : w.falling s.desk s.mark k = true)
local notation "D" => (bud h.board.w k)
local notation "T" => (tip h.board.w k)
local notation "A" => s.desk.s
local notation "B" => (s.desk.s.g.block D)
include h mk pay

theorem flag : s.mark B = some D ∧ (A).g.role D = .plus := by
  obtain ⟨d,tag,side,plus⟩ := Books.fallRead pay
  have blank := (h.escrow.marks _ _ tag).2.2 k mk
  have either := (h.escrow.own _ mk _ mk).mpr rfl
  have eq : D = d := by
    change (if w.sets k (w.link k).1 then (w.link k).2 else (w.link k).1) = d
    split <;> grind
  rw [eq]
  exact ⟨(h.escrow.marks _ _ tag).2.1.symm ▸ tag,plus⟩

theorem tagAll (mi : i∈s.desk.shelf.axes) :
    w.sets k i = true ↔ (A).g.block i = B ∧ i ≠ D := by
  have tag := (h.flag mk pay).1
  constructor
  · intro on
    have slot := RebuildMove.budSlot h.board.w k
    have eq := h.escrow.atKey mk on
    have same := h.escrow.inner _ mk
    change D = (w.link k).1 ∨ D = (w.link k).2 at slot
    exact ⟨by rcases slot with l|r; exact eq.symm.trans (congrArg _ l.symm); exact eq.symm.trans (same.trans (congrArg _ r.symm)),
      fun e => Bool.false_ne_true (((h.escrow.marks _ _ tag).2.2 _ mk).symm.trans (e ▸ on))⟩
  rintro ⟨block,ne⟩
  exact h.ports.donor h.escrow.toNetwork mk (block.symm ▸ tag) mi ne
    (RebuildMove.budSlot h.board.w k)

def father (a : Desk F P) (d : Nat) := (a.s.prev (a.s.g.block d)).getD 0

theorem returning : (A).prev B = some (father s.desk D) ∧ (A).ReverseAt sc D := by
  obtain ⟨label,send⟩ := h.flag mk pay
  have pa : (A).prev B = some (father s.desk D) := by
    unfold father
    cases mt : (A).prev B with
    | none => have no := (h.plain.root _ send mt).symm.trans label; contradiction
    | some x => rfl
  have back := h.armed.ready.active _ _ send pa
  rw [label] at back
  refine ⟨pa,(back.2.resolve_left ?_).2⟩
  intro eq
  exact (h.armed.ready.live.book.parent _ _ send pa).2.2.1 ((congrArg (A).g.role eq).trans send)

theorem negative (cab : Cabinet s w) (same : l.desk = s.desk) :
    Negative l h.board k (father s.desk D) ((A).entry D) sc := by
  have tag := h.flag mk pay
  obtain ⟨pa,back⟩ := h.returning mk pay
  have v := h.armed.ready.live
  have reach := v.book.entrance tag.2 pa
  have diff : (A).entry D ≠ D := fun eq =>
    (v.book.parent _ _ tag.2 pa).2.2.1 ((congrArg (A).g.role eq).trans tag.2)
  refine ⟨⟨(h.escrow.marks _ _ tag.1).2.2,?_,?_⟩,?_,?_,?_,?_,?_⟩
  · intro i mi inside
    rw [same]
    exact ((h.tagAll mk pay (h.rowOrder.mem_iff.mpr mi)).mp inside).1
  · rw [same]
    exact back.choose_spec.names
  · rw [same];exact back
  · rw [same];exact pa
  · rw [same]
  · exact (h.tagAll mk pay (v.bound _ reach.1)).mpr ⟨reach.2,diff⟩
  · intro j mj ij x out edge
    rw [same] at out ⊢
    have ax := h.rowOrder.mem_iff.mpr mj
    have key := ((h.tagAll mk pay ax).mp ij).1
    have oc : (A).g.block x ≠ (A).g.block j := fun e => out (e.trans key)
    have openJ := h.shield.openEdges j x edge.symm (fun e => oc e.symm)
    refine ⟨?_,openJ.resolve_right (fun off => v.idle _ ax off _ tag.2 key.symm)⟩
    intro eq
    subst j
    exact oc (cab.kept.enclosed h.escrow.toNetwork v.sparse mk x edge.symm).symm

#print axioms flag
#print axioms returning
#print axioms negative
end PortChart.Exit.Station
