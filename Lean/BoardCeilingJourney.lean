import BoardCeiling
import PortChartRackFrame
/-!
# One-sided reserve over normalized iterations

This includes the actual restart layout in which an unadvertised
member of a dormant block is silent minus rather than idle. Zero-cost
edits except a fold leave every height exactly unchanged.
-/
namespace PortChart.Exit.Ceiling
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ForestLine.Executable BoardCalendar
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {s : Frontline F P} {w : Books P}
  {i j k t b : Nat} (old : Ceiling s.desk w) (g : Station sc u s w)
omit [LT P] [Std.LawfulOrderLT P] [OrderedAdd P] [Field F] [DecidableEq F] [DecidableLE P] [DecidableEq P] in
theorem fresh {g : ForestLine.Executable.Shelf F} {origin : Lex P} {routes : Nat→List Nat} :
    Ceiling (Reopen.stage u g w origin routes).desk w := fun _ _ => Std.le_refl _

include old g

theorem fuseAt (hit : s.desk.meet=some (i,j))
    (same : s.desk.ancestorAt i=s.desk.ancestorAt j)
    (fr : s.desk.shelf.Fresh (s.desk.tag (s.desk.indexedFork i j) t b)) :
    let z := s.fuseAt i j t b
    Ceiling z.desk (w.fuse s i j t b) := by
  let c := s.desk.indexedFork i j
  have v := g.armed.ready
  have f := v.live.forkRead hit same
  have legal := v.live.routed v.active hit f
  have net := g.escrow.toNetwork
  change Ceiling
    ((s.desk.route s.mark c).apply s.desk c t b)
    (w.respond s.desk c t b (s.desk.route s.mark c))
  generalize route : s.desk.route s.mark c=response at *
  cases legal with
  | fuse _ =>
    obtain ⟨r,stem⟩ := g.plain.normal v.live f (v.live.found hit).2.2
    exact old.folded net fr stem
  | scrub direct _ => exact old
  | swing turn _ _ => exact old

theorem next {z : Frontline F P} (e : s.next=some z) : Ceiling z.desk (w.next s) := by
  unfold Frontline.next at e
  unfold Books.next
  cases m : s.desk.meet with
  | none =>
    rw [m] at e
    cases q : s.desk.discover with
    | none => simp [q] at e
    | some p =>
      obtain ⟨i,j⟩ := p
      simp only [q,Option.some.injEq] at e
      subst z
      exact old
  | some p =>
    obtain ⟨i,j⟩ := p
    rw [m] at e
    by_cases same : s.desk.ancestorAt i=s.desk.ancestorAt j
    · simp only [ite_eq_left same,Option.some.injEq] at e
      subst z
      exact old.fuseAt g m same (s.desk.fresh _)
    simp [same] at e

omit g in
theorem journey {z : Frontline F P} {v : Books P} (j : Journey sc u s w z v) :
    Ceiling z.desk v := by
  induction j with
  | zero h e => exact old.next h e
  | move h _ _ pos => exact old.ticked h.escrow.toNetwork h.ports h.armed.ready.live.book (Std.le_of_lt pos)
  | refl => exact old
  | trans _ _ l r => exact r (l old)

theorem run : Ceiling s.run.last.desk (w.run s) := old.journey g.journey


#print axioms fresh
#print axioms fuseAt
#print axioms run
#print axioms journey
end PortChart.Exit.Ceiling
