import BoardLace
/-!
One-key reopening: actual Schur table and child addresses. There is
no live-state assertion at an artificial intermediate instant between
erasing the old bud and reattaching its children.
-/
namespace BoardCalendar
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable
  ParityBud RebuildGeometry RebuildLive RebuildBorderShape RebuildRetire
  RebuildBorder RebuildRep
open ForestLine (Touch)
open RebuildMove (bud tip)
variable {F P : Type} [Field F] [IntModule P] {s : Log F P}
  {b : RebuildLive.State F (Lex P)} {i j k x g r e p y z : Nat} {m : k ∈ b.w.keys}
  {δ : Lex P} [LE P] {sc : Scalars P}

def openOne (s : Log F P) (b : RebuildLive.State F (Lex P)) (k : Nat)
    (m : k ∈ b.w.keys) (e p : Nat) (δ : Lex P) : Desk F P :=
  let q := retired b k m
  let w := s.desk.shelf
  ⟨{w with D := D q.w, E := E q.w, M := q.M},
   (s.desk.bump δ).s.lace (bud b.w k) e p⟩

namespace Break
variable (a : Break s b k r g m sc δ) (u : Relay s b k r e p m δ)
include a

theorem oldNegative : (s.desk.bump δ).s.ReverseAt sc (bud b.w k) := by
  obtain ⟨n,h⟩ := a.neg.back
  refine ⟨n,h.parent,h.names,h.ports,h.stem,h.entry,?_,h.normal⟩
  intro i mi
  have q := (h.ports i).mpr (.inl mi)
  have notIdle : s.desk.s.NotIdle := fun _ h => a.old.notIdle h
  have neg := notIdle.dormant q.1 (fun si => h.stem ((h.names _).mp ⟨si,q.2⟩ ▸ mi))
  have pos := ((h.names _).mpr rfl).1
  change ParityPriceRead.Enc sc (move (s.desk.s.g.role i) (s.desk.s.g.h i) δ -
    -move (s.desk.s.g.role (bud b.w k)) (s.desk.s.g.h (bud b.w k)) δ) _
  rw [neg,pos,move,move]
  rw [show s.desk.s.g.h i + δ - -(s.desk.s.g.h (bud b.w k) - δ) =
    s.desk.s.g.h i - -s.desk.s.g.h (bud b.w k) by grind only]
  exact h.price i mi

theorem oldOut (off : s.desk.s.g.block i ≠ s.desk.s.g.block (bud b.w k))
    (member : i ∈ b.w.panel) : i ∈ (retired b k m).w.panel := by
  have nt : i ≠ tip b.w k := fun eq =>
    off (a.neg.block _ member (eq.symm ▸ (RebuildMove.sides m).1))
  have nb : i ≠ bud b.w k := fun eq => off (congrArg s.desk.s.g.block eq)
  apply clean a.br.toExt member
  · change i ≠ (b.w.t k).1
    unfold bud at nb; unfold tip at nt
    split at nb <;> split at nt <;> grind only
  change i ≠ (b.w.t k).2
  unfold bud at nb; unfold tip at nt
  split at nb <;> split at nt <;> grind only

theorem childOut (sx : s.desk.s.g.role x = .plus)
    (pa : s.desk.s.prev (s.desk.s.g.block x) = some (bud b.w k)) :
    s.desk.s.g.block x ≠ s.desk.s.g.block (bud b.w k) :=
  fun e => Nat.ne_of_gt (a.old.book.parent _ _ sx pa).2.1 (congrArg s.desk.s.depth e)

theorem noTip (off : s.desk.s.g.block i ≠ s.desk.s.g.block (bud b.w k)) :
    ¬Touch b.M i (tip b.w k) := by
  intro hit
  have mt := List.mem_append_right (ends b.w.G) (slotEnd m (RebuildMove.tipSlot b.w k))
  exact (a.neg.wall _ mt (RebuildMove.sides m).1 i off hit).1 rfl

theorem external (oi : s.desk.s.g.block i ≠ s.desk.s.g.block (bud b.w k))
    (oj : s.desk.s.g.block j ≠ s.desk.s.g.block (bud b.w k))
    (li : i ∈ b.w.panel) (lj : j ∈ b.w.panel) : (retired b k m).M i j = b.M i j := by
  have sch := a.br.sch i (a.oldOut oi li) j (a.oldOut oj lj)
  rw [←sch]
  apply Classical.byContradiction
  intro h
  obtain ⟨r0,c0⟩ := RebuildGraftDual.changed h
  have ni := a.noTip oi
  have nj := a.noTip oj
  unfold tip at ni nj
  split at ni
  next yes => rw [ite_eq_left yes] at nj; exact nj (.inr c0)
  next no => exact ni (.inl r0)

theorem axes : (openOne s b k m e p δ).shelf.axes.Perm (retired b k m).w.panel :=
  RebuildRep.concat (s:=retired b k m) a.part

theorem outside (oi : s.desk.s.g.block i ≠ s.desk.s.g.block (bud b.w k))
    (oj : s.desk.s.g.block j ≠ s.desk.s.g.block (bud b.w k))
    (li : i ∈ b.w.panel) (lj : j ∈ b.w.panel) :
    Touch (retired b k m).M i j ↔ Touch s.desk.shelf.M i j := by
  have eq : s.desk.shelf.M = b.M := a.chart.matrix
  unfold Touch
  rw [a.external oi oj li lj,a.external oj oi lj li,eq]

include u
theorem port : (s.desk.bump δ).s.Lace sc (bud b.w k) r e p :=
  ⟨a.current.book,a.oldNegative,a.neg.pa,
   a.neg.block _ (insidePanel a.br.toExt u.entry) u.source,
   a.neg.block _ (insidePanel a.br.toExt u.exit) u.target,u.distinct,u.tight,u.weight⟩

theorem bounded : (openOne s b k m e p δ).unrestricted := by
  intro i active
  apply (a.axes).mem_iff.mpr
  change (if s.desk.s.g.block i = s.desk.s.g.block (bud b.w k) then decide (i = p ∨ i = e)
    else s.desk.s.candidate i) = true at active
  split at active
  · rcases _root_.of_decide_eq_true active with eq|eq
    · exact eq.symm ▸ u.exit
    exact eq.symm ▸ u.entry
  next n => exact a.oldOut n (a.chart.axes.mem_iff.mp (a.old.bound _ active))

theorem marked : (openOne s b k m e p δ).marked := by
  intro i active
  have l := a.port u
  by_cases eq : s.desk.s.g.block i = s.desk.s.g.block (bud b.w k)
  · exact ⟨p,l.plus,l.output.trans eq.symm⟩
  have old : s.desk.s.candidate i = true := by
    simpa [openOne,Book.lace,Desk.bump,Book.bump,advance,eq] using active
  obtain ⟨x,sx,mx⟩ := a.old.active _ old
  refine ⟨_,l.pass sx,?_⟩
  exact (l.name x).1.trans mx

omit u in
theorem idle : (openOne s b k m e p δ).neutral := by
  intro i live mi x sx eq
  change (if s.desk.s.g.block i = s.desk.s.g.block (bud b.w k) then
    (if i = p then Role.plus else Role.minus) else s.desk.s.g.role i) = .idle at mi
  split at mi
  · split at mi <;> contradiction
  next no =>
    have old := a.chart.axes.mem_iff.mpr (insidePanel a.br.toExt (a.axes.mem_iff.mp live))
    change s.desk.s.g.block x = s.desk.s.g.block i at eq
    have ox : s.desk.s.g.block x ≠ s.desk.s.g.block (bud b.w k) := fun y => no (eq.symm.trans y)
    have sender : s.desk.s.g.role x = .plus := by
      simpa [openOne,Book.lace,Desk.bump,Book.bump,advance,ox] using sx
    exact a.old.idle i old mi x sender eq

theorem links : (openOne s b k m e p δ).s.Links (retired b k m).M := by
  intro i q si par
  let d := bud b.w k
  have l := a.port u
  by_cases eq : s.desk.s.g.block i = s.desk.s.g.block d
  · change ((s.desk.bump δ).s.lace d e p).prev (s.desk.s.g.block i) = _ at par
    rw [eq] at par
    have next : r = q := Option.some.inj (l.next.symm.trans par)
    subst q
    change Touch _ r (if s.desk.s.g.block i = s.desk.s.g.block d then e else _)
    rw [ite_eq_left eq]
    exact u.left
  have old : s.desk.s.g.role i = .plus :=
    (Book.Lace.away (e:=e) (p:=p) (a:=(s.desk.bump δ).s) eq).1.symm.trans si
  change (s.desk.s.prev (s.desk.s.g.block i)).map (Book.reroute d p) = some q at par
  obtain ⟨z,pz,rfl⟩ := Option.map_eq_some_iff.mp par
  change Touch _ _ (if s.desk.s.g.block i = s.desk.s.g.block d then e else _)
  rw [ite_eq_right eq,Book.reroute]
  split
  next yes => subst z; exact u.right _ old pz
  next no =>
    obtain ⟨mGate,cGate,_⟩ := a.old.receives old pz
    have plus := (a.old.book.parent _ _ old pz).1
    have oz : s.desk.s.g.block z ≠ s.desk.s.g.block d :=
      fun q => no ((a.neg.single _).mp ⟨plus,q⟩)
    exact (a.outside oz (fun h => eq (cGate.symm.trans h))
      (a.chart.axes.mem_iff.mp (a.old.live plus))
      (a.chart.axes.mem_iff.mp mGate.1)).mpr (a.old.links _ _ old pz)

#print axioms oldNegative
#print axioms external
#print axioms port
#print axioms bounded
#print axioms marked
#print axioms idle
#print axioms links
end Break
end BoardCalendar
