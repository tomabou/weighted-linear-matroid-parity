import BoardBend
/-!
Cancellation at the parent contact forces a switch, and no other
equal-height candidate can have a pre-existing parent contact.
-/
namespace BoardCalendar
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable
  ParityBud RebuildGeometry RebuildLive RebuildBorderShape RebuildRetire RebuildBorder
open ForestLine (Touch)
open RebuildMove (bud tip)
variable {F P : Type} [Field F] [IntModule P] {s : Log F P}
  {b : RebuildLive.State F (Lex P)} {j k g r : Nat} {m : k ∈ b.w.keys}
  {δ : Lex P} [LE P] {sc : Scalars P}

structure Negative (s : Log F P) (b : RebuildLive.State F (Lex P))
    (k r g : Nat) (sc : Scalars P) : Prop extends Face s b k where
  back : s.desk.s.ReverseAt sc (bud b.w k)
  pa : s.desk.s.prev (s.desk.s.g.block (bud b.w k)) = some r
  entrance : g = s.desk.s.entry (bud b.w k)
  inside : b.w.S k g = true
  wall : ∀ j, j ∈ b.w.panel → b.w.S k j = true →
    ∀ a, s.desk.s.g.block a ≠ s.desk.s.g.block (bud b.w k) →
    Touch b.M a j → j ≠ tip b.w k ∧ s.desk.s.candidate j = true

namespace Negative
variable (h : Negative s b k r g sc) (v : s.desk.LiveState sc) (ds : Displays (s.tick δ) b)
include h v

theorem parent : s.desk.s.g.role r = .plus ∧
    s.desk.s.g.block r ≠ s.desk.s.g.block (bud b.w k) := by
  have u := v.book.parent _ _ ((h.single _).mpr rfl).1 h.pa
  exact ⟨u.1,fun e=>Nat.ne_of_lt u.2.1 (congrArg _ e)⟩

theorem reaches : Touch s.desk.shelf.M r g := by
  rw [h.entrance]
  exact v.links _ _ ((h.single _).mpr rfl).1 h.pa

include ds
theorem locates (hk : k ∈ b.w.keys) :
    r ∈ (retired b k hk).w.panel ∧ g ∈ (retired b k hk).w.panel ∧ ¬Touch b.M r (tip b.w k) := by
  have live := ds.axes.mem_iff.mp (v.live (h.parent v).1)
  have edge : Touch b.M r g := by rw [←ds.matrix];exact h.reaches v
  have gt : g ∈ b.w.panel := by
    rw [h.entrance]
    exact ds.axes.mem_iff.mp (v.bound _ (v.book.entrance ((h.single _).mpr rfl).1 h.pa).1)
  have off := (h.parent v).2
  have bound := h.wall _ gt h.inside _ off edge
  have inT := List.mem_append_right (ends b.w.G) (slotEnd hk (RebuildMove.tipSlot b.w k))
  refine ⟨?_,survives hk gt h.inside bound.1,
    fun x=>(h.wall _ inT (RebuildMove.sides hk).1 _ off x).1 rfl⟩
  have nt : r≠tip b.w k := fun e=>off (h.block _ live (e.symm ▸ (RebuildMove.sides hk).1))
  have nb : r≠bud b.w k := fun e=>off (congrArg _ e)
  apply clean (RebuildRetire.ext hk) live
  · change r ≠ (b.w.t k).1
    unfold tip at nt;unfold bud at nb;split at nt <;> split at nb <;> grind only
  change r ≠ (b.w.t k).2
  unfold tip at nt;unfold bud at nb;split at nt <;> split at nb <;> grind only

theorem tight (hk : k ∈ b.w.keys) : BoardHeight.h b r + BoardHeight.h b g = 0 := by
  obtain ⟨hr,hg,_⟩ := h.locates v ds hk
  rw [←ds.height _ (insidePanel (RebuildRetire.ext hk) hr),
    ←ds.height _ (insidePanel (RebuildRetire.ext hk) hg)]
  have send := ((h.single _).mpr rfl).1
  have old := (v.receives send h.pa).2.2
  have gate : s.desk.s.g.role g=.minus := by rw [h.entrance];exact receiverMinus v send h.pa
  have same : s.desk.s.g.h r + s.desk.s.g.h g = 0 := by rw [h.entrance];exact old
  change move (s.desk.s.g.role r) (s.desk.s.g.h r) δ +
    move (s.desk.s.g.role g) (s.desk.s.g.h g) δ = 0
  rw [(h.parent v).1,gate,move,move]
  grind only

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
theorem noOther (hk : k ∈ b.w.keys) (live : j ∈ b.w.panel) (inside : b.w.S k j = true)
    (ne : j≠g) (eq : BoardHeight.h b j = BoardHeight.h b g) : ¬Touch b.M r j := by
  intro arc
  have port := h.wall _ live inside _ (h.parent v).2 arc
  obtain ⟨n,back⟩ := h.back
  have vertex : n.live j := by
    rcases (back.ports _).mp ⟨port.2,h.block _ live inside⟩ with y|e
    · exact y
    rw [e,(RebuildMove.sides hk).2] at inside
    contradiction
  have bound := h.locates v ds hk
  have mg := insidePanel (RebuildRetire.ext hk) bound.2.1
  rw [←ds.height _ live,←ds.height _ mg] at eq
  change move (s.desk.s.g.role j) (s.desk.s.g.h j) δ =
    move (s.desk.s.g.role g) (s.desk.s.g.h g) δ at eq
  rw [h.toFace.minus v ds hk inside live,h.toFace.minus v ds hk h.inside mg,move,move] at eq
  have same : s.desk.s.g.h j=s.desk.s.g.h g := by grind only
  exact ne ((nodeInject back vertex (h.entrance ▸ same)).trans h.entrance.symm)

theorem switch (valid : RebuildPrices.Feasible b.w b.cs b.M b.p)
    (br : Border (retired b k m) b k) (edge : TipEdge b k g j)
    (cancel : ¬Touch (retired b k m).M r g) :
    Touch (retired b k m).M r j ∧ BoardHeight.h b j = BoardHeight.h b g ∧
    Touch b.M (tip b.w k) g ∧ BoardHeight.h b g = BoardHeight.h b (bud b.w k) := by
  obtain ⟨hr,hg,notip⟩ := h.locates v ds m
  have hit : Touch b.M r g := by rw [←ds.matrix];exact h.reaches v
  obtain ⟨hd,ht⟩ := altered br hr hg hit cancel notip
  have paid := limit valid br h.top h.inside (h.tight v ds m) hd ht
  obtain ⟨live,inside,nt,ne,arc,eq⟩ := edge
  have same := (tipPrice br h.top inside eq).trans paid.symm
  have clear := h.noOther v ds m live inside ne same
  rw [←ds.matrix] at hd arc clear
  exact ⟨redirect ds v.sparse br hr (survives m live inside nt) hd.symm arc clear,same,ht,paid⟩

#print axioms parent
#print axioms locates
#print axioms tight
#print axioms noOther
#print axioms switch
end Negative
end BoardCalendar
