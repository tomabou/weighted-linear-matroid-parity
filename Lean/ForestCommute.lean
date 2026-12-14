import ForestExtended

/-! The complete parent walk, routing and external scan of the
second-collision packet commute with off-axis allocation. -/
namespace ForestLine.Executive.Extended
open Lean.Grind ParityCode ParityExplore ParitySenderTrack ParitySenderPair
  ParitySenderScan
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P]
  [DecidableEq P] [DecidableLE P] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P] {u : Input F P} {sc : Scalars P}
  {k : Packet u sc} {s : Nat → Nat → Bool} {b : Nat → Nat} (a : Extended k s b)

theorem climbEq (n : Nat) {i : Nat} (si : k.p.g.role i = .plus) (xs : List Nat) :
    climb a.units n i xs = climb k.p.units n i xs := by
  induction n generalizing i xs with
  | zero => rfl
  | succ n ih =>
    rw [climb,climb,a.block (k.onChart si)]
    rw [show a.units.prev = k.p.units.prev from rfl]
    cases eq : k.p.units.prev (k.p.g.block i) with
    | none => rfl
    | some j => exact ih (k.p.units.parent i j si eq).1 _

theorem trackEq {i : Nat} (si : k.p.g.role i = .plus) :
    track a.units i = track k.p.units i := by
  rw [track,track,a.block (k.onChart si),a.climbEq _ si]
  rfl

theorem rootEq {i : Nat} (si : k.p.g.role i = .plus) :
    root a.units i = root k.p.units i := by
  rw [root,root,a.trackEq si]
  exact a.block (k.onChart (start (generated k.p.units si).2))

theorem pathEq {i j : Nat} (si : k.p.g.role i = .plus) (sj : k.p.g.role j = .plus) :
    path a.atlas i j = path k.p.atlas i j := by
  simp only [path,ParitySenderTrack.run,a.trackEq si,a.trackEq sj]
  rfl

theorem slotEq (pts : List Nat) (i : Nat) :
    ParitySenderScan.slot a.atlas pts i = ParitySenderScan.slot k.p.atlas pts i := by
  have role : a.g.role = k.p.g.role := rfl
  have keyEq : ParitySenderScan.key a.units = ParitySenderScan.key k.p.units := rfl
  have wantedEq : wanted a.units = wanted k.p.units := rfl
  have shift : a.atlas.shift = k.p.atlas.shift := rfl
  by_cases si : k.p.g.role i = .plus
  · cases h : pts.find? (wanted k.p.units (k.p.atlas.shift - ParitySenderScan.key k.p.units i)) with
    | none => simp [ParitySenderScan.slot,role,keyEq,wantedEq,shift,si,h]
    | some j =>
      have accepted := List.find?_some h
      have sj : k.p.g.role j = .plus := (_root_.of_decide_eq_true accepted).1
      simp [ParitySenderScan.slot,role,keyEq,wantedEq,shift,si,h,a.block (k.onChart si),a.block (k.onChart sj)]
  · simp [ParitySenderScan.slot,role,si]

theorem checkEq {D E : List Nat}
    (d : (k.p.D++k.p.U).Perm D) (e : (k.p.E++k.p.W).Perm E) :
    check (RouteDual.dual a.agree d e) = check k.p.dual := by
  have nd : ∀ i ∈ k.p.B ++ D, i ∉ k.p.N ++ E := by
    have h := dis k.valid
    simp only [X,Y,List.mem_append,d.mem_iff,e.mem_iff] at h ⊢
    exact h
  funext ⟨i,j⟩
  apply Bool.eq_iff_iff.mpr
  exact (ParitySenderScan.test _ nd).trans (ParitySenderScan.test k.p.dual (dis k.valid)).symm

theorem found {D E : List Nat}
    (d : (k.p.D++k.p.U).Perm D) (e : (k.p.E++k.p.W).Perm E) :
    ParitySenderScan.find a.atlas (RouteDual.dual a.agree d e) k.p.pts = meet k.p := by
  rw [meet,ParitySenderScan.find,ParitySenderScan.find,queries,queries,
    funext (a.slotEq k.p.pts),a.checkEq d e]

#print axioms climbEq
#print axioms trackEq
#print axioms rootEq
#print axioms pathEq
#print axioms slotEq
#print axioms checkEq
#print axioms found

end ForestLine.Executive.Extended
