import Packet

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The normal pair survives the measured correction as a tight
nonzero pivot.  All remaining incidences of its tip are internal,
including those with nonzero slack. -/
namespace TicketPivot
open Lean.Grind ParityCode ParityPrice ParityGrowthSolve ParityBud
  ParityCollision ImmReady ImmBuild ParityGuard ImmPanel ParityDial
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P]
    [DecidableEq P] [DecidableLE P] [LT P] [Std.IsLinearOrder P]
    [Std.LawfulOrderLT P] [OrderedAdd P] {u : Input F P} {sc : Scalars P}
    (w : Packet.Ticket u sc)

theorem edge :
    w.p.graph.edge (row u w.t (ImmData.parent w.z)) (col u w.t (ImmData.parent w.z)) := by
  let b := ready u sc w.h.1 w.h.2.2.2 w.m
  let r := ImmData.parent w.z
  let g := ImmData.gate w.z
  let a := ImmData.child w.z
  obtain ⟨_,_,v,_,_,_,f,m,h,q⟩ := w.checked
  have old := ImmApply.edits u sc b w.h.1 w.h.2.2.2 w.h.2.2.1
  have pre : (G u w.t w.z r g a).edge (row u w.t r) (col u w.t r) := by
    unfold row col
    split
    · exact (old.tip _).mpr (.inr (.inr rfl))
    exact (old.bud _).mpr (.inl rfl)
  have same : (front u w.t w.z r g a).block (row u w.t r) =
      (front u w.t w.z r g a).block (col u w.t r) := by
    unfold row col
    split <;> rw [ImmFrame.tip,ImmFrame.bud]
  have next := (EdgeStep.inner v f _ _ same).mpr pre
  rw [w.p.dual.edge,w.hit.vert,w.hit.cut,w.hit.cuts,w.hit.members,
    w.hit.updated,w.hit.basis,w.hit.rest,w.hit.rowSlot,w.hit.colSlot,
    w.hit.pending.1,w.hit.pending.2,m,h,q]
  exact next

theorem df3 : sep w.p.dual.S w.p.dual.q w.p.dual.cs
    (row u w.t (ImmData.parent w.z)) (col u w.t (ImmData.parent w.z)) =
    w.p.dual.h (row u w.t (ImmData.parent w.z)) +
    w.p.dual.h (col u w.t (ImmData.parent w.z)) :=
  ((w.p.dual.edge _ _).mp (edge w)).2

theorem pivot : w.p.M (row u w.t (ImmData.parent w.z)) (col u w.t (ImmData.parent w.z)) ≠ 0 := by
  have x : row u w.t (ImmData.parent w.z) ∈ ParityExplore.X w.p := by
    rw [ParityExplore.X,w.hit.rowSlot]
    simp
  rcases ((w.p.dual.edge _ _).mp (edge w)).1 with ⟨_,_,nz⟩|⟨_,h,_⟩
  · exact nz
  exact (ParityExplore.dis w.hit.valid _ x h).elim

theorem contact : w.p.M (row u w.t (ImmData.parent w.z)) (col u w.t (ImmData.parent w.z)) ≠ 0 ∧
    (∀ j, w.p.M (T u) j ≠ 0 → j = ImmData.gate w.z ∨ j = ImmData.child w.z ∨ j = D u) ∧
    (∀ i, w.p.M i (T u) ≠ 0 → i = ImmData.gate w.z ∨ i = ImmData.child w.z ∨ i = D u) := by
  let b := ready u sc w.h.1 w.h.2.2.2 w.m
  let r := ImmData.parent w.z
  let g := ImmData.gate w.z
  let a := ImmData.child w.z
  let fr := front u w.t w.z r g a
  obtain ⟨_,_,v,_,_,_,f,m,_⟩ := w.checked
  have inner (i : Nat) (ne : i ≠ T u)
      (forbidden : Outside fr (T u) i →
        ImmSpeed.velocity u w.t w.z g a (w.t.B++[row u w.t r]) (T u) = fr.role (T u)) :
      i = g ∨ i = a ∨ i = D u := by
    by_cases h : Outside fr (T u) i
    · have role := forbidden h
      rw [ImmSpeed.velocity,if_pos (.inl rfl)] at role
      have live := ParityGrowth.live u w.t.B w.z.h w.z.forest _
        ((ImmFrame.sender u _ _ _ _ _ _).mp role.symm)
      exact (fresh u _ (.inl rfl) live).elim
    have eq : fr.block (T u) = fr.block i := Classical.byContradiction h
    have inside := (ImmGeometry.inner u b i).mp (eq.symm.trans (ImmFrame.tip _ _ _ _ _ _))
    rcases inside with e|e|e|e
    · exact (ne e).elim
    · exact .inr (.inr e)
    · exact .inl e
    exact .inr (.inl e)
  have apart (i j : Nat) (nz : w.p.M i j ≠ 0) : i ≠ j := by
    obtain ⟨x,y⟩ := w.hit.valid.support i j nz
    exact fun e => ParityExplore.dis w.hit.valid _ x (e.symm ▸ y)
  refine ⟨pivot w,?_,?_⟩
  · intro j nz
    apply inner j (apart _ _ nz).symm
    rw [w.hit.updated,m] at nz
    exact fun ext => ((ReadyClip.holds v f _ _ nz).2.2.2.2.contact ext).1
  intro i nz
  apply inner i (apart _ _ nz)
  rw [w.hit.updated,m] at nz
  exact fun ext => ((ReadyClip.holds v f _ _ nz).2.2.2.2.contact (Ne.symm ext)).2

#print axioms edge
#print axioms df3
#print axioms pivot
#print axioms contact
end TicketPivot
