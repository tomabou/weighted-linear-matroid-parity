import BoardTrueAgain
/-!
Every *proper* child in a dormant or backward occupied unit retains
positive mass. In particular a simultaneous zero-cost fold inside
a forward unit cannot later reappear as a nested unpaid reverse child.
-/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ForestLine.Executable ParityProjection BoardCalendar
open ForestLine.Executable.Desk (Response)
variable {F P : Type} [IntModule P] [LE P]
  {u : Input F P} {a : Desk F P} {s : Frontline F P} {sc : Scalars P}
  {mark : Nat → Option Nat} {w : Books P} {i j k d x y r t b : Nat} {c : Cutout}

def Substantial (a : Desk F P) (mark : Nat→Option Nat) (w : Books P) :=
  ∀ k∈w.cs, ∀ d, mark (a.s.g.block (w.link k).1)=some d → a.s.g.role d ≠ .minus →
    d ≠ w.stalk k → 0<w.q k

namespace Substantial
variable (v : Substantial a mark w) (n : Network u a mark w)
include v n

theorem ticked (δ : Lex P) :
    Substantial (a.bump δ) mark (w.tick a mark δ) := by
  intro k m d md role diff
  change mark (a.s.g.block (w.link k).1)=some d at md
  change d≠w.stalk k at diff
  have paid := v k m d md role diff
  have blank := (n.marks _ _ md).2.2 k m
  have sep := (n.own k m k m).mpr rfl
  have both : (w.link k).1 ≠ d ∧ (w.link k).2 ≠ d := by
    unfold Books.stalk at diff
    split at diff <;> grind
  change 0<(w.tick a mark δ).q k
  simp only [Books.tick,velocity,←n.inner k m,md,ite_eq_right both.1,ite_eq_right both.2]
  rw [AddCommMonoid.zero_add,AddCommMonoid.add_zero];exact paid

variable [Field F]
theorem rose (live : a.LiveState sc)
    (rest : a.Sleeping sc mark s.pool) (quiet : a.Quiet s.pool)
    (hit : a.Discovery x y) :
    Substantial (a.wake (s.pool y) x y) mark w := by
  intro k m d md role
  apply v k m d md
  intro minus
  by_cases same : a.s.g.block (w.link k).1 = a.s.g.block y
  · have old := hit.real live
    obtain ⟨_,_,acts⟩ := rest y old hit.idle
    change mark (a.s.g.block (w.link k).1) = some d at md
    rw [same] at md
    rw [md] at acts
    have idle := quiet _ old hit.idle d (.inl acts.2)
    rw [minus] at idle
    contradiction
  have block : a.s.g.block d ≠ a.s.g.block y :=
    fun eq => same ((n.marks _ _ md).2.1.symm.trans eq)
  exact role (by change (a.s.wake (s.pool y) x y).g.role d = .minus; simp [Book.wake,block,minus])

theorem swing (md : mark (a.s.g.block i)=some i) :
    Substantial (a.swing i r) mark w := by
  intro k m d tag active diff
  change mark (a.s.g.block (w.link k).1)=some d at tag
  have off : a.s.g.block d≠a.s.g.block i := by
    intro eq
    have id : d=i := Option.some.inj (tag.symm.trans
      ((congrArg mark ((n.marks _ _ tag).2.1.symm.trans eq)).trans md))
    subst d
    exact active (by change (a.s.reorient i).g.role i=.minus; simp [Book.reorient])
  exact v k m d tag (fun no=>active ((Book.Turning.outside off).trans no)) diff

variable (fr : a.shelf.Fresh (a.tag c t b)) (plan : a.s.Plan c t b) (stem : a.s.before c=some r)
include fr plan stem
theorem folded : Substantial (a.clip c t b) (Response.fuse.next a c b mark) (w.folder a c t b) := by
  unfold Books.folder
  rw [stem]
  generalize install w.p a.s.g.h (a.tag c t b) = p
  let z := w.attach (Desk.spare w.cs) (area a c t) (joint a t b r) p
  change Substantial _ _ z
  intro k m d md role diff
  rcases Band.markRead stem md with ⟨_,rfl⟩|⟨off,tag⟩
  · exact False.elim (role (by simp [Desk.clip,Book.fold]))
  rcases List.mem_cons.mp m with eq|mk
  · subst k
    have link : z.link (Desk.spare w.cs) = joint a t b r := ite_eq_left rfl
    rw [link] at off
    have eq : (a.clip c t b).s.g.block (joint a t b r).1 = a.s.tipKey c := by
      unfold joint
      split
      · exact (a.s.stemKey c t b).1
      · exact (a.s.stemKey c t b).2
    exact False.elim (off (eq.symm ▸ plan.tip))
  have free : Desk.spare w.cs ∉ w.cs := fun e => Nat.lt_irrefl _ (Desk.spareGt e)
  have link : z.link k=w.link k := (Books.atOld free mk).1
  have sets : z.sets k=w.sets k := (Books.atOld free mk).2.1
  have mass : z.q k=w.q k := (Books.atOld free mk).2.2
  rw [link] at tag off
  rw [Books.stalk,sets,link] at diff
  rw [mass]
  have order := n.axes mk
  have away : ¬a.s.activeKey c (a.s.g.block (w.link k).1) := by
    intro yes
    exact off (((Book.oldAxis fr order.1).2.trans (Book.fused yes)).symm ▸ plan.tip)
  rw [(Band.untouched (mark:=mark) fr plan order.1 away).1] at tag
  obtain ⟨axis,key,_⟩ := n.marks _ _ tag
  apply v _ mk d tag _ diff
  rw [←(Band.untouched (mark:=mark) fr plan axis (key.symm ▸ away)).2.1]
  exact role

#print axioms ticked
#print axioms swing
#print axioms folded
end Substantial
end PortChart.Exit
