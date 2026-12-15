import BoardReserveAction
/-!
# A forward fusion cannot manufacture a reserve

Only old exterior blocks can have a nonforward mark afterwards. Thus
both ends of every relevant entry lie outside the border rectangle.
-/
namespace PortChart.Exit.Reserve
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ForestLine.Executable ParityProjection BoardCalendar
open ForestLine (Touch)
open ForestLine.Executable.Desk (Response)
variable {F P : Type} [Field F] [IntModule P] [LE P]
  {u : Input F P} {a : Desk F P} {s : Frontline F P}
  {mark : Nat → Option Nat} {w : Books P} {i j k d x y r t b : Nat} {c : Cutout}
  (v : Reserve a mark w) (n : Network u a mark w)
  (fr : a.shelf.Fresh (a.tag c t b)) (plan : a.s.Plan c t b)
  (stem : a.s.before c=some r)
include v n fr plan

theorem past (mk : k∈w.cs) (i : Nat) (inside : w.sets k i = true)
    (off : ¬a.s.activeKey c ((a.clip c t b).s.g.block (w.link k).1))
    (tag : mark ((a.clip c t b).s.g.block (w.link k).1) = some d)
    (dead : (a.clip c t b).s.g.role d ≠ .minus)
    (hit : Touch (a.clip c t b).shelf.M (w.stalk k) i) : i = w.tip k := by
  have order := n.axes mk
  have free : ¬a.s.activeKey c (a.s.g.block (w.link k).1) := by
    intro yes
    have eq : (a.clip c t b).s.g.block (w.link k).1 = a.s.tipKey c :=
      (Book.oldAxis fr order.1).2.trans (Book.fused yes)
    exact off (eq.symm ▸ plan.tip)
  have same := (Band.untouched (mark:=mark) fr plan order.1 free).1
  rw [same] at tag
  obtain ⟨axis,key,_⟩ := n.marks _ _ tag
  have prior : a.s.g.role d ≠ .minus := by
    rw [←(Band.untouched (mark:=mark) fr plan axis (key.symm ▸ free)).2.1]
    exact dead
  have mi := n.loc.scope k mk _ inside
  have md := (n.stalk mk).1
  have oi : (a.tag c t b).inside i = false :=
    Bool.eq_false_iff.mpr (fun e => free ((n.atKey mk inside).symm ▸ (Shelf.inside fr mi).mp e))
  have od : (a.tag c t b).inside (w.stalk k) = false :=
    Bool.eq_false_iff.mpr (fun e => free ((n.stalk mk).2.1 ▸ (Shelf.inside fr md).mp e))
  change Touch (a.shelf.applyClip (a.tag c t b)).M (w.stalk k) i at hit
  rw [Touch,Shelf.sameExterior fr md mi od oi,Shelf.sameExterior fr mi md oi od] at hit
  exact v k mk d tag prior i inside hit

include stem
theorem folded : Reserve (a.clip c t b) (Response.fuse.next a c b mark) (w.folder a c t b) := by
  unfold Books.folder
  rw [stem]
  generalize install w.p a.s.g.h (a.tag c t b) = p
  let z := w.attach (Desk.spare w.cs) (area a c t) (joint a t b r) p
  change Reserve _ _ z
  intro k m d md role i inner hit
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
  rw [link] at tag off
  rw [sets] at inner
  rw [Books.stalk,sets,link] at hit
  rw [Books.tip,sets,link]
  exact v.past n fr plan mk i inner off tag role hit

#print axioms past
#print axioms folded
end PortChart.Exit.Reserve
