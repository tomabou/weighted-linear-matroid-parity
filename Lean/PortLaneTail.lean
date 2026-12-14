import PortLaneOrder

/-! Taking one candidate from the selected lane advances the exact
stable merged stream by one element, not just its multiset. -/
namespace PortLaneTail
open Lean.Grind PortDeadlineTree PortLaneHeads
open PortLaneOrder (ordered)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {K A : Type} [LE K] [DecidableLE K] [Std.IsLinearOrder K]

def select : Lanes K A d → Option (Route d)
  | .leaf _ xs => xs.head?.map (fun _ => .here)
  | .fork l r =>
    match l.heads.best,r.heads.best with
    | none,_ => (select r).map .right
    | some _,none => (select l).map .left
    | some a,some b =>
      if a.1≤b.1 then (select l).map .left else (select r).map .right

theorem leafEntry (x : Lanes K A d) (e : Entry K × A) (nonempty : (ordered x).head?=some e) :
    ∃ r, select x=some r ∧ x.slot r=e.1.2 ∧
      ordered (x.advance r)=(ordered x).tail ∧
      (x.column r).head?=some (e.1.1,e.2) := by
  induction x generalizing e with
  | leaf i xs =>
    cases xs with
    | nil => simp [ordered] at nonempty
    | cons a as =>
      cases e with
      | mk z b =>
        obtain ⟨k,j⟩ := z
        simp [ordered] at nonempty
        obtain ⟨⟨ha,hb⟩,hc⟩ := nonempty
        subst k j b
        exact ⟨.here,rfl,rfl,rfl,by cases a; rfl⟩
  | fork l r il ir =>
    have bl := PortLaneOrder.head l
    have br := PortLaneOrder.head r
    cases hl : ordered l with
    | nil =>
      have m : (ordered r).head?=some e := by simpa [ordered,hl] using nonempty
      obtain ⟨q,p,tag,adv,front⟩ := ir e m
      have lb : l.heads.best=none := by simpa [hl] using bl.symm
      exact ⟨.right q,by simp [select,lb,p],tag,by simp [Lanes.advance,ordered,hl,adv],front⟩
    | cons a as =>
      have lb : l.heads.best=some a.1 := by simpa [hl] using bl.symm
      cases hr : ordered r with
      | nil =>
        have m : (ordered l).head?=some e := by simpa [ordered,hr] using nonempty
        obtain ⟨q,p,tag,adv,front⟩ := il e m
        have rb : r.heads.best=none := by simpa [hr] using br.symm
        exact ⟨.left q,by simp [select,lb,rb,p],tag,by simp [Lanes.advance,ordered,hr,adv],front⟩
      | cons b bs =>
        have rb : r.heads.best=some b.1 := by simpa [hr] using br.symm
        by_cases h : a.1.1≤b.1.1
        · have m : (ordered l).head?=some e := by
            rw [hl]; simpa [ordered,hl,hr,PortLaneOrder.compare,h] using nonempty
          obtain ⟨q,p,tag,adv,front⟩ := il e m
          exact ⟨.left q,by simp [select,lb,rb,h,p],tag,
            by simp [Lanes.advance,ordered,hl,hr,PortLaneOrder.compare,h,adv],front⟩
        · have m : (ordered r).head?=some e := by
            rw [hr]; simpa [ordered,hl,hr,PortLaneOrder.compare,h] using nonempty
          obtain ⟨q,p,tag,adv,front⟩ := ir e m
          exact ⟨.right q,by simp [select,lb,rb,h,p],tag,
            by simp [Lanes.advance,ordered,hl,hr,PortLaneOrder.compare,h,adv],front⟩

#print axioms leafEntry
end PortLaneTail
