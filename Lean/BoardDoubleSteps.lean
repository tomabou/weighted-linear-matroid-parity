import BoardDoubleBirth
/-! Inner bud protection is stable under unrestricted phase actions. -/
namespace PortChart.Exit.Double
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ForestLine.Executable BoardCalendar
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {s : Frontline F P} {w : Books P}
  {i j k t b : Nat} (old : Double s.desk.shelf w) (g : Station sc u s w)
include old g

theorem fuseAt (hit : s.desk.meet=some (i,j))
    (same : s.desk.ancestorAt i=s.desk.ancestorAt j)
    (fr : s.desk.shelf.Fresh (s.desk.tag (s.desk.indexedFork i j) t b)) :
    let z := s.fuseAt i j t b
    Double z.desk.shelf (w.fuse s i j t b) := by
  let c := s.desk.indexedFork i j
  have v := g.armed.ready
  have f := v.live.forkRead hit same
  have legal := v.live.routed v.active hit f
  have net := g.escrow.toNetwork
  change Double ((s.desk.route s.mark c).apply s.desk c t b).shelf
    (w.respond s.desk c t b (s.desk.route s.mark c))
  generalize route : s.desk.route s.mark c=response at *
  cases legal with
  | fuse _ =>
    obtain ⟨r,stem⟩ := g.plain.normal v.live f (v.live.found hit).2.2
    exact Double.folded fr v.live.sparse net old stem
  | scrub direct _ => exact old.scrub g (scrubEntry v.active route direct)
  | swing turn _ _ => exact old.swing g (Desk.swingRead route) turn

theorem next {z : Frontline F P} (e : s.next=some z) : Double z.desk.shelf (w.next s) := by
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
    Double z.desk.shelf v := by
  induction j with
  | zero h e => exact old.next h e
  | move => exact old
  | refl => exact old
  | trans _ _ l r => exact r (l old)

theorem run : Double s.run.last.desk.shelf (w.run s) := old.journey g.journey

#print axioms fuseAt
#print axioms journey
#print axioms run
end PortChart.Exit.Double
