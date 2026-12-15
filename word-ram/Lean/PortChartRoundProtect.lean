import PortChartRoundSealed

/-! A mutation keeps sealed identities closed and seals the unique new
one. Counterpart for caller-assigned slots included; no slot allocator is
part of this implication. -/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable
open ParityDefect (defect)
open ParityBridge (Basis)
open PortPivot (normalized)
open Reopen Reopen.Gauge Reopen.Gauge.Heritage Reopen.Gauge.Mixed
open PortController (span)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
set_option maxRecDepth 7000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w : Books P}
  {xs routes : Nat→List Nat} {h : Harvest F P} {i j : Nat} {storage : Nat→Nat→List Nat}
variable {z : Frontline F P} {b : Books P} {k t d : Nat} {δ : Lex P}
open ParityGuard (Closed)
open ParityGuard ParityBud ParitySenderTrack BoardCalendar
open Station (forgetKey)
variable {l : Log F P} {q : Pocket F P} {r : Nat} {c : Cutout}


theorem Sealed.fuseAt (v : Sealed s w k) (h : Station sc u s w)
    (hit : s.desk.meet=some (i,j)) (same : s.desk.ancestorAt i=s.desk.ancestorAt j)
    (fr : s.desk.shelf.Fresh (s.desk.tag (s.desk.indexedFork i j) t d)) :
    Sealed (s.fuseAt i j t d) (w.fuse s i j t d) k := by
  let c:=s.desk.indexedFork i j
  have r:=h.armed.ready
  have f:=r.live.forkRead hit same
  have legal:=r.live.routed r.active hit f
  change Sealed ⟨(s.desk.route s.mark c).apply s.desk c t d,
    (s.desk.route s.mark c).next s.desk c d s.mark,s.pool⟩
    (w.respond s.desk c t d (s.desk.route s.mark c)) k
  generalize route : s.desk.route s.mark c=response at *
  cases legal with
  | fuse _ =>
    obtain ⟨i,stem⟩:=h.plain.normal r.live f (r.live.found hit).2.2
    exact v.fold h.escrow.toNetwork fr
      (r.live.book.plan (b:=r.live.family) rfl rfl f (r.live.free fr)) stem
  | scrub _ _ => exact v
  | swing _ _ _ => exact v.turn h.escrow.toNetwork (Desk.swingRead route) _

theorem Sealed.next (v : Sealed s w k) (h : Station sc u s w) (e : s.next=some z) :
    Sealed z (w.next s) k := by
  unfold Frontline.next at e
  unfold Books.next
  cases m : s.desk.meet with
  | none =>
    rw [m] at e
    cases q : s.desk.discover with
    | none => simp [q] at e
    | some pair =>
      obtain ⟨i,j⟩ := pair
      simp only [q,Option.some.injEq] at e
      subst z
      exact v.wake h q
  | some pair =>
    obtain ⟨i,j⟩ := pair
    rw [m] at e
    by_cases same : s.desk.ancestorAt i=s.desk.ancestorAt j
    · simp only [ite_eq_left same,Option.some.injEq] at e
      subst z
      exact v.fuseAt h m same (s.desk.fresh _)
    simp [same] at e

theorem Sealed.bornCase (h : Station sc u s w)
    (hit : s.desk.meet=some (i,j)) (same : s.desk.ancestorAt i=s.desk.ancestorAt j)
    (t d : Nat) :
    ((w.fuse s i j t d).cs=w.cs) ∨
    ((w.fuse s i j t d).cs=Desk.spare w.cs::w.cs ∧
      Sealed (s.fuseAt i j t d) (w.fuse s i j t d) (Desk.spare w.cs)) := by
  let c:=s.desk.indexedFork i j
  have r:=h.armed.ready
  have f:=r.live.forkRead hit same
  obtain ⟨i,stem⟩:=h.plain.normal r.live f (r.live.found hit).2.2
  unfold Frontline.fuseAt Books.fuse
  dsimp only
  change ((w.respond s.desk c t d (s.desk.route s.mark c)).cs=w.cs) ∨
    ((w.respond s.desk c t d (s.desk.route s.mark c)).cs=Desk.spare w.cs::w.cs ∧
    Sealed ⟨(s.desk.route s.mark c).apply s.desk c t d,
      (s.desk.route s.mark c).next s.desk c d s.mark,s.pool⟩
      (w.respond s.desk c t d (s.desk.route s.mark c)) (Desk.spare w.cs))
  cases s.desk.route s.mark c with
  | scrub | swing => exact .inl rfl
  | fuse =>
    refine .inr ⟨?_,Sealed.born stem t d w⟩
    change (w.folder s.desk c t d).cs=_
    unfold Books.folder
    rw [show s.desk.s.before c=some i from stem]
    rfl

variable (a : RoundState sc u s w routes storage)
include a in
theorem RoundState.edited (e:s.next=some z) :
    (w.next s).cs=w.cs ∨
      ((w.next s).cs=Desk.spare w.cs::w.cs ∧ Sealed z (w.next s) (Desk.spare w.cs)) := by
  unfold Frontline.next at e
  unfold Books.next
  cases m : s.desk.meet with
  | none => exact .inl rfl
  | some pair =>
    obtain ⟨i,j⟩ := pair
    rw [m] at e
    by_cases same : s.desk.ancestorAt i=s.desk.ancestorAt j
    · simp only [ite_eq_left same,Option.some.injEq] at e
      subst z
      exact Sealed.bornCase a.mounted.st m same _ _
    simp [same] at e

include a in
theorem RoundState.afterEdit (e:s.next=some z) (m:k∈(w.next s).cs) :
    k∈w.cs ∨ Sealed z (w.next s) k := by
  rcases a.edited e with same|⟨born,new⟩
  · exact .inl (same ▸ m)
  rw [born,List.mem_cons] at m
  exact m.elim (fun eq=>.inr (eq.symm ▸ new)) .inl

variable {a}
theorem RoundState.Release.born (h : RoundState.Release a l δ t d k q)
    (used : q.result.spent=true) :
    Sealed q.result.front q.result.book (Desk.spare (w.cs.erase k)) := by
  obtain ⟨pre,r,p,xs,app,tree,_,_,_,_,_,hot⟩:=h.split.detail
  obtain ⟨_,st,_,sf,bk,_⟩:=hot used
  rw [sf,bk]
  exact Sealed.born st t d _

theorem RoundState.Release.afterCap (h : RoundState.Release a l δ t d k q)
    (m : i∈q.result.book.cs) :
    i∈w.cs.erase k ∨ Sealed q.result.front q.result.book i := by
  rw [h.indexed.labels] at m
  cases used:q.result.spent with
  | false => rw [used] at m; exact .inl m
  | true =>
    rw [used,ite_eq_left rfl,List.mem_cons] at m
    exact m.elim (fun eq=>.inr (eq.symm ▸ h.born used)) .inl

#print axioms Sealed.fuseAt
#print axioms Sealed.next
#print axioms Sealed.bornCase
#print axioms RoundState.edited
#print axioms RoundState.afterEdit
#print axioms RoundState.Release.born
#print axioms RoundState.Release.afterCap
end PortChart.Exit
