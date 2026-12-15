import RouteLocal
import TicketAtlas

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The sender and receiver certificates survive the reservation of
new names outside the original axes. -/
namespace TicketLocal
open Lean.Grind ParityCode ParityExplore ParitySenderPair ParitySenderCuts
  TicketAtlas

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P]
  [DecidableEq P] [DecidableLE P] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P] {u : Input F P} {sc : Scalars P}
  (w : Packet.Ticket u sc)

theorem same : RouteDual.Agree w.p (s w) := fun k _ _ hi => FreshGate.onAxis _ k hi

theorem locality : Local (atlas w) := by
  have loc := w.hit.valid.loc
  refine ⟨confined w,?_,?_⟩
  · intro i si
    exact RouteLocal.port (same w) (out w si) (out w si)
      (w.p.atlas.output i si).1 (loc.out i si)
  · intro i j si e
    rw [TicketAtlas.block w (sender w si)] at e
    have small : w.p.atlas.I i ++ w.p.atlas.J i ⊆ axis w.p := by
      intro x hx
      exact (List.mem_append.mp hx).elim (fun hi => ins w si e hi) (fun hi => out w si hi)
    obtain ⟨port,one⟩ := loc.ins i j si e
    exact ⟨RouteLocal.port (same w) small (ins w si e) (w.p.atlas.input i j si e).1 port,
      RouteLocal.one (same w) small one⟩

theorem marks : Marks (atlas w) := by
  have m := w.hit.valid.marks
  constructor
  · intro t ht i si
    exact RouteLocal.mark (same w) (out w si) (fun _ h => m.left _ h i si) t ht
  · intro t ht i j si e
    rw [TicketAtlas.block w (sender w si)] at e
    exact RouteLocal.mark (same w) (ins w si e) (fun _ h => m.right _ h i j si e) t ht

#print axioms same
#print axioms locality
#print axioms marks
end TicketLocal
