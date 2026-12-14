import BoardReserveFold
/-!
Closure of the two-sided reserve through actual same-time steps and
arbitrary interleaved clock advances. No assumption on intermediate
reserve tests or the shape of the collision sequence.
-/
namespace PortChart.Exit.Reserve
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ForestLine.Executable BoardCalendar
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {s : Frontline F P} {w : Books P}
  {i j k t b : Nat} (old : Reserve s.desk s.mark w) (g : Station sc u s w)
include old g

theorem fuseAt (hit : s.desk.meet=some (i,j))
    (same : s.desk.ancestorAt i=s.desk.ancestorAt j)
    (fr : s.desk.shelf.Fresh (s.desk.tag (s.desk.indexedFork i j) t b)) :
    let z := s.fuseAt i j t b
    Reserve z.desk z.mark (w.fuse s i j t b) := by
  let c := s.desk.indexedFork i j
  have v := g.armed.ready
  have f := v.live.forkRead hit same
  have legal := v.live.routed v.active hit f
  have net := g.escrow.toNetwork
  change Reserve
    ((s.desk.route s.mark c).apply s.desk c t b)
    ((s.desk.route s.mark c).next s.desk c b s.mark)
    (w.respond s.desk c t b (s.desk.route s.mark c))
  generalize route : s.desk.route s.mark c=response at *
  cases legal with
  | fuse _ =>
    obtain ⟨r,stem⟩ := g.plain.normal v.live f (v.live.found hit).2.2
    exact old.folded net fr (v.live.book.plan (b:=v.live.family) rfl rfl f (v.live.free fr)) stem
  | scrub direct _ => exact old.scrub net v.live (scrubEntry v.active route direct) direct
  | swing turn _ _ => exact old.swing net (Desk.swingRead route) turn

theorem next {z : Frontline F P} (e : s.next=some z) : Reserve z.desk z.mark (w.next s) := by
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
      have v := g.armed.ready
      obtain ⟨_,send,idle,tie,edge⟩ := v.live.discovered q
      exact old.rose (s:=s) (x:=i) (y:=j) g.escrow.toNetwork v.live v.rest g.armed.quiet ⟨send,idle,edge,tie⟩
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
    Reserve z.desk z.mark v := by
  induction j with
  | zero h e => exact old.next h e
  | move => exact old.ticked _
  | refl => exact old
  | trans _ _ l r => exact r (l old)

theorem run : Reserve s.run.last.desk s.run.last.mark (w.run s) := old.journey g.journey

omit g in
theorem ready {z : Frontline F P} {v : Books P} (j : Journey sc u s w z v)
    (start : Station sc u s w) (cab : Cabinet s w) (mk : k∈v.cs)
    (pay : v.falling z.desk z.mark k = true) :
    ParentReady (j.after start).board k :=
  (j.after start).locked mk pay (cab.journey j) (old.journey j)

#print axioms fuseAt
#print axioms next
#print axioms journey
#print axioms ready
end PortChart.Exit.Reserve
