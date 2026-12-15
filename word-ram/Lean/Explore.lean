import Restart

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
For a post-update ticket touching the new normal unit, the final
sender contributes the fresh tip to its arm. Transfer.split places
every non-retiring path vertex among the original endpoints. Tickets
specify empty retirement axes, so their current transfer type cannot
certify this exchange.
-/
namespace Explore
open Lean.Grind ParityCode ParityBud ParityCollision ParityGuard ParityExplore
  ParityHunt ParitySenderTrack ParitySenderPair ParityBridge ParityPad ParityDefect
variable {F P S T : Type} [IntModule P] [LE P] [DecidableLE P] [DecidableEq P]
  [Field F] [DecidableEq F] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P}

theorem lastPiece {V K L Q : Type} {g : Frame V K Q} {w : ParityUnits.Units g L}
    {G : ParityBR.Graph V} (A : Atlas w G) {v x : V} {xs : List V}
    (h : Way w v xs x) : A.J x ⊆ arm A v xs := by
  induction h with
  | last => exact List.subset_append_left _ _
  | next _ _ _ ih =>
    intro i mi
    rw [arm,tail_step]
    exact List.mem_append_right _ (List.mem_append_right _ (ih mi))

theorem outlet {V K L Q : Type} {g : Frame V K Q} {w : ParityUnits.Units g L}
    {G : ParityBR.Graph V} (A : Atlas w G) {x : V} (h : g.role x = .plus) :
    A.J x ⊆ ParitySenderTrack.run A x :=
  lastPiece A (generated w h).2

variable (k : Packet.Ticket u sc)

theorem name (i : Nat) (hi : i ∈ ends (lines u)) :
    k.p.g.block i = ParityGrowthWide.block u i := by
  rw [k.hit.coords,ParityGrowthWide.outside u _ hi]
  exact if_neg (fun h => ImmReady.fresh u i h hi)

theorem real (i : Nat) (si : k.p.g.role i = .plus) : i ∈ ends (lines u) := by
  rw [k.hit.coords] at si
  apply ParityGrowth.live u k.t.B k.z.h k.z.forest i
  exact (ImmFrame.sender u k.t k.z (ImmData.gate k.z) (ImmData.child k.z)
    (k.t.B++[ImmBuild.row u k.t (ImmData.parent k.z)]) i).mp si

theorem climbEq (n i : Nat) (xs : List Nat) (si : k.p.g.role i = .plus) :
    climb k.p.units n i xs = ParityRaw.rise u k.z.forest n i xs := by
  induction n generalizing i xs with
  | zero => rfl
  | succ n ih =>
    rw [climb,ParityRaw.rise,k.hit.prev,name k i (real k i si)]
    cases e : k.z.forest.parent (ParityGrowthWide.block u i) with
    | none => rfl
    | some j =>
      have p : k.p.units.prev (k.p.g.block i) = some j := by
        rw [k.hit.prev,name k i (real k i si),e]
      exact ih _ _ (k.p.units.parent _ _ si p).1

theorem raw (i : Nat) (hi : i ∈ ends (lines u)) (si : k.p.g.role i = .plus) :
    root k.p.units i = ParityRaw.base u k.z.forest i := by
  have hs := start (generated k.p.units si).2
  rw [root,name k _ (real k _ hs),track,climbEq k _ _ _ si,k.hit.heights,name k i hi]
  rfl

theorem noTransfer {x y : Nat} {B' : List Nat}
    (sx : k.p.g.role x = .plus) (sy : k.p.g.role y = .plus)
    (uses : x = ImmData.child k.z ∨ y = ImmData.child k.z)
    (l : Transfer k.p x y B') : False := by
  have tip : ImmReady.T u ∈ k.p.atlas.J (ImmData.child k.z) := by
    rw [k.hit.outlet]
    simp [ImmAtlas.output]
  have touched : ImmReady.T u ∈ path k.p.atlas x y := by
    rcases uses with rfl|rfl
    · exact List.mem_append_left _ (outlet k.p.atlas sx tip)
    · exact List.mem_append_right _ (outlet k.p.atlas sy tip)
  have split := l.split.mem_iff.mp touched
  rw [k.hit.pending.1,k.hit.pending.2,List.append_nil,List.append_nil] at split
  apply ImmReady.fresh u (ImmReady.T u) (.inl rfl)
  apply k.hit.valid.part.mem_iff.mpr
  rcases List.mem_append.mp split with mr|mz
  · exact List.mem_append_left _ (l.slots.labels.old.mem_iff.mpr (List.mem_append_right _ mr))
  · exact List.mem_append_right _ (l.slots.labels.enter mz)

theorem no (strong : Strong k.p.g k.i k.j) (diff : root k.p.units k.i ≠ root k.p.units k.j)
    (uses : k.i = ImmData.child k.z ∨ k.j = ImmData.child k.z)
    {b : Restart.Actions u sc S T} {I : S → Prop} {J : T → Prop}
    (q : Restart.Tasks b I J) : False := by
  have base : Basis (matrix u) u.rows k.p.B := by rw [k.hit.basis]; exact k.h.1.basis
  have pos : 0 < defect k.p.B (lines u) := by rw [k.hit.basis]; exact k.h.2.1
  rcases k.hit.branch with ⟨_,m|m⟩|⟨_,_,n⟩
  · obtain ⟨l,_⟩ := q.edges.augment k base pos k.i k.j m diff
    exact noTransfer k strong.2.1 strong.2.2 uses l
  · obtain ⟨l,_⟩ := q.edges.augment k base pos k.j k.i m (Ne.symm diff)
    exact noTransfer k strong.2.2 strong.2.1 uses.symm l
  · exact n strong

#print axioms lastPiece
#print axioms outlet
#print axioms name
#print axioms real
#print axioms climbEq
#print axioms raw
#print axioms noTransfer
#print axioms no
end Explore
