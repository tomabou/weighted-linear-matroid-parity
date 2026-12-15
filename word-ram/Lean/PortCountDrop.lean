import PortCountRisk

/-! Strict lexicographic descent of every actual forward same-clock
edit. The impossible reversal is excluded by the live mark itself. -/
namespace PortChart.Exit.Potential
open Lean.Grind ParityCode ParityPrice ParityGuard
open ForestLine.Executable
open ForestLine.Executable.Desk (Response)

variable {F P : Type} [Field F] [IntModule P] [LE P]
  {s z : Frontline F P} {u : Input F P} {sc : Scalars P}
  {w : Books P} {i j : Nat}

def Down (s z : Frontline F P) :=
  rank z.desk z.mark<rank s.desk s.mark ∨
    (rank z.desk z.mark=rank s.desk s.mark ∧ z.width=s.width ∧
      (risk z.desk).length < (risk s.desk).length)

variable [DecidableEq F] [DecidableEq P] [DecidableLE P] [LT P]
  [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem joined (a : Station sc u s w) (fwd : Forward s.desk s.mark)
    (hit : s.desk.meet=some (i,j)) (same : s.desk.ancestorAt i=s.desk.ancestorAt j) :
    Down s (s.joining i j) := by
  let v := a.armed.ready.live
  let c := s.desk.indexedFork i j
  let t := s.desk.vacant
  let arrive (e : Response) : Frontline F P :=
    ⟨e.apply s.desk c t (t+1),e.next s.desk c (t+1) s.mark,s.pool⟩
  have f : Fork v.family i j c := v.forkRead hit same
  have fr := s.desk.fresh c
  have plan := v.book.plan rfl rfl f (v.free fr)
  obtain ⟨r,stem⟩ := a.plain.indexed v hit same
  have fuse (h : 2≤(c.keys s.desk.s.g.block).length ∨ s.mark (s.desk.s.tipKey c)=none) :
      Down s (arrive .fuse) := .inl (lost v f fr plan stem h)
  change Down s (arrive (s.desk.route s.mark c))
  unfold Desk.route
  split
  · rename_i one
    have p := v.direct hit f one
    cases e : s.mark (s.desk.s.g.block c.neck) with
    | none =>
      obtain ⟨k,eq⟩ := List.length_eq_one_iff.mp one
      have l := f.leader
      have h := f.root.2.1
      rw [eq,List.mem_singleton] at l h
      have sameKey : s.desk.s.tipKey c=s.desk.s.g.block c.neck := l.trans h.symm
      exact fuse (.inr (sameKey.symm ▸ e))
    | some d =>
      have ne : d≠c.neck := by
        rintro rfl
        have eq := (fwd _ _ e).symm.trans f.root.1
        contradiction
      simp only [ite_eq_right ne]
      exact .inr ⟨rfl,rfl,clearing v a.armed.ready.side p⟩
  · rename_i many
    have := f.positive
    exact fuse (.inl (by omega))

theorem drop (a : Station sc u s w) (fwd : Forward s.desk s.mark)
    (step : s.next=some z) : Down s z := by
  unfold Frontline.next at step
  cases h : s.desk.meet with
  | none =>
    rw [h] at step
    cases q : s.desk.discover with
    | none => simp [q] at step
    | some p =>
      obtain ⟨i,j⟩ := p
      simp only [q,Option.some.injEq] at step
      subst z
      have v := a.armed.ready.live
      obtain ⟨_,_,idle,_,hit⟩ := v.discovered q
      exact .inl (wake (x:=i) (s.pool j) (Shelf.places v.sparse hit).2 idle)
  | some p =>
    obtain ⟨i,j⟩ := p
    rw [h] at step
    by_cases same : s.desk.ancestorAt i=s.desk.ancestorAt j
    · simp only [ite_eq_left same,Option.some.injEq] at step
      subst z
      exact joined a fwd h same
    simp [same] at step

#print axioms joined
#print axioms drop

end PortChart.Exit.Potential
