import BoardTrueRate
/-!
The protected reserve changes height at exactly the signed movement
rate of each stored coordinate all along an actual normalized journey.
Only future release candidates need this; hidden forward labels do not.
-/
namespace PortChart.Exit.TrueRate
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ForestLine.Executable BoardCalendar
open ForestLine.Executable.Desk (Response)
open ParityProgressWitness (height)
variable {F P : Type} [Field F] [IntModule P] [LE P]
  {u : Input F P} {a : Desk F P}
  {mark : Nat → Option Nat} {w : Books P} {d x y r b t : Nat} {c : Cutout}

theorem folded (v : TrueRate a mark w) (n : Network u a mark w)
    (fr : a.shelf.Fresh (a.tag c t b)) (plan : a.s.Plan c t b)
    (stem : a.s.before c=some r) :
    TrueRate (a.clip c t b) (Response.fuse.next a c b mark) (w.folder a c t b) := by
  intro i mi d md role
  rcases Band.markRead stem md with ⟨_,rfl⟩|⟨off,tag⟩
  · exact False.elim (role (by simp [Desk.clip,Book.fold]))
  obtain ⟨axis,away,same⟩ := Band.outside fr plan mi (plan.away off)
  rw [same] at tag
  have live := (n.marks _ _ tag).1
  have far : ¬a.s.activeKey c (a.s.g.block d) := by
    rw [(n.marks _ _ tag).2.1]
    exact away
  have rd := (Band.untouched (mark:=mark) fr plan live far).2.1
  have ri := (Band.untouched (mark:=mark) fr plan axis away).2.1
  obtain ⟨price,vel⟩ := v i axis d tag (fun e => role (rd.trans e))
  refine ⟨?_,fun ne => ri.trans ((vel ne).trans (congrArg reverseRole rd.symm))⟩
  have free : Desk.spare w.cs ∉ w.cs := fun e => Nat.lt_irrefl _ (Desk.spareGt e)
  have base : (a.clip c t b).s.g.h i = height w.sets w.cs (posted w a c t b) w.q i := by
    change (a.s.fold c t b).g.h i = _
    rw [(Book.oldAxis fr axis).1,price,ParityProgressWitness.height,
      ParityProgressWitness.height,posted,oldPrice fr axis]
  unfold Books.folder
  rw [stem]
  exact base.trans (newMetrics (q:=w.q) (p:=posted w a c t b) (S:=w.sets) free (area a c t) i i).2.symm

#print axioms folded
end PortChart.Exit.TrueRate

namespace PortChart.Exit.TrueRate
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ForestLine.Executable BoardCalendar
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {s : Frontline F P} {w : Books P}
  {i j k t b : Nat} (old : TrueRate s.desk s.mark w) (g : Station sc u s w)
include old g

theorem fuseAt (hit : s.desk.meet=some (i,j))
    (same : s.desk.ancestorAt i=s.desk.ancestorAt j)
    (fr : s.desk.shelf.Fresh (s.desk.tag (s.desk.indexedFork i j) t b)) :
    let z := s.fuseAt i j t b
    TrueRate z.desk z.mark (w.fuse s i j t b) := by
  let c := s.desk.indexedFork i j
  have v := g.armed.ready
  have f := v.live.forkRead hit same
  have legal := v.live.routed v.active hit f
  have net := g.escrow.toNetwork
  change TrueRate
    ((s.desk.route s.mark c).apply s.desk c t b)
    ((s.desk.route s.mark c).next s.desk c b s.mark)
    (w.respond s.desk c t b (s.desk.route s.mark c))
  generalize route : s.desk.route s.mark c=response at *
  cases legal with
  | fuse _ =>
    obtain ⟨r,stem⟩ := g.plain.normal v.live f (v.live.found hit).2.2
    exact old.folded net fr (v.live.book.plan (b:=v.live.family) rfl rfl f (v.live.free fr)) stem
  | scrub direct _ => exact old.scrub _ _
  | swing turn _ _ => exact old.swing net (Desk.swingRead route) _

theorem next {z : Frontline F P} (e : s.next=some z) : TrueRate z.desk z.mark (w.next s) := by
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
    TrueRate z.desk z.mark v := by
  induction j with
  | zero h e => exact old.next h e
  | move h _ _ _ => exact old.ticked h.escrow.toNetwork h.ports _
  | refl => exact old
  | trans _ _ l r => exact r (l old)

theorem run : TrueRate s.run.last.desk s.run.last.mark (w.run s) := old.journey g.journey


#print axioms fuseAt
#print axioms run
#print axioms journey
end PortChart.Exit.TrueRate
