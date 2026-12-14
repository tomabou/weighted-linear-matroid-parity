import ForestDeskState

/-! A live desk needs only protection on current occupied parents.
The stronger all-passive separation need not survive an exchange. -/
namespace ForestLine.Executable.Desk.LiveState
open Lean.Grind ParityPrice ParityCode ParityGuard ParityUnits
variable {F P : Type} [Field F] [IntModule P] [LE P]
  {a : Desk F P} {sc : Scalars P} (v : a.LiveState sc)
  {u : Units a.s.g Nat} {c : Cutout} {x y i r z t d : Nat}
include v

theorem oldStem (prev : u.prev = a.s.prev) (f : Fork u x y c)
    (stem : a.s.before c = some z) :
    a.s.prev (a.s.g.block c.neck) = some z ∧
    a.s.g.block z ∉ c.keys a.s.g.block ∧
    Touch a.shelf.M z (a.s.mouth c) := by
  have e : c.parent a.s.g.block u.prev = some z := by rw [prev]; exact stem
  have pr := f.root.2.2.trans e
  rw [prev] at pr
  exact ⟨pr,(f.incoming e).2.2,v.links _ _ f.root.1 pr⟩

theorem postBud (prev : u.prev = a.s.prev) (f : Fork u x y c)
    (fresh : a.shelf.Fresh (a.tag c t d))
    (stem : a.s.before c = some z) :
    Touch (a.clip c t d).shelf.M z d := by
  have ⟨_,out,link⟩ := v.oldStem prev f stem
  have ext : (a.tag c t d).inside z = false := by
    simp [Desk.tag,Cutout.clip,out]
  exact Shelf.parentBud v.sparse fresh stem ext link

variable [Std.IsLinearOrder P] [OrderedAdd P]

theorem fixedParent (prev : u.prev = a.s.prev) (f : Fork u x y c)
    (fresh : a.shelf.Fresh (a.tag c t d)) (mi : a.s.g.role i = .plus)
    (out : a.s.g.block i ∉ c.keys a.s.g.block)
    (pi : a.s.prev (a.s.g.block i) = some r) :
    Touch (a.clip c t d).shelf.M r (a.s.gate (a.s.g.block i)) := by
  have old := v.links _ _ mi pi
  obtain ⟨hi,hj⟩ := Shelf.places v.sparse old
  obtain ⟨_,gi,ti⟩ := v.receives mi pi
  have oj : (a.tag c t d).inside (a.s.gate (a.s.g.block i)) = false := by
    simp [Desk.tag,Cutout.clip,gi,out]
  let D := (a.shelf.applyClip (a.tag c t d)).M
  let j := a.s.gate (a.s.g.block i)
  by_cases same : D r j = a.shelf.M r j ∧ D j r = a.shelf.M j r
  · change D r j ≠ 0 ∨ D j r ≠ 0
    rw [same.1,same.2]
    exact old
  obtain ⟨z,stem,on,pair,pivot⟩ := Shelf.mixed fresh hi hj oj same
  obtain ⟨pz,outer,_⟩ := v.oldStem prev f (z:=z) stem
  obtain ⟨_,gz,tz⟩ := v.receives f.root.1 pz
  have between : Outside a.s.g i c.neck := fun e => out (e.symm ▸ f.root.2.1)
  have gates : Outside a.s.g j (a.s.mouth c) :=
    fun e => between ((gi.symm.trans e).trans gz)
  have line : Outside a.s.g r z :=
    fun e => outer (e ▸ (Shelf.inside fresh hi).mp on)
  have upper := v.across gates pair
  have lower := v.across line pivot.symm
  change 0 ≤ a.s.g.h (a.s.gate (a.s.g.block i)) +
      a.s.g.h (a.s.gate (a.s.g.block c.neck)) at upper
  have eq : a.s.g.h r + a.s.g.h z = 0 := by grind only
  exact False.elim (v.protect i c.neck r z mi f.root.1 pi pz between line eq pivot.symm pair)

theorem clippedLinks (prev : u.prev = a.s.prev) (depth : u.depth = a.s.depth)
    (f : Fork u x y c) (fresh : a.shelf.Fresh (a.tag c t d)) :
    (a.clip c t d).s.Links (a.clip c t d).shelf.M := by
  change (a.s.fold c t d).Links _
  intro i r si pr
  have plan := v.book.plan prev depth f (v.free fresh)
  by_cases center : (a.s.fold c t d).g.block i = a.s.tipKey c
  · rw [center] at pr ⊢
    have pr' : a.s.before c = some r := by
      simpa only [Book.fold,↓reduceIte] using pr
    rw [show (a.s.fold c t d).gate (a.s.tipKey c) = d from ite_eq_left rfl]
    exact v.postBud prev f fresh pr'
  have point := (plan.plus v.book i).mp si
  have cand := point.elim (fun a => a.1) v.book.candidate
  have block := plan.oldKey cand
  have no : ¬ a.s.activeKey c (a.s.g.block i) := fun act =>
    center (block.trans ((plan.keyTest i).mpr act))
  have sender := point.resolve_left (fun e => no e.2.1)
  have fixed : (a.s.fold c t d).g.block i = a.s.g.block i :=
    block.trans (ite_eq_right no)
  have prior : a.s.prev (a.s.g.block i) = some r :=
    (show (a.s.fold c t d).prev ((a.s.fold c t d).g.block i) =
      a.s.prev (a.s.g.block i) from
        (ite_eq_right center).trans (congrArg a.s.prev fixed)).symm.trans pr
  have gate : (a.s.fold c t d).gate ((a.s.fold c t d).g.block i) =
      a.s.gate (a.s.g.block i) :=
    (ite_eq_right center).trans (congrArg a.s.gate fixed)
  rw [gate]
  exact v.fixedParent prev f fresh sender no prior

theorem clippedDual (prev : u.prev = a.s.prev)
    (f : Fork u x y c) (fresh : a.shelf.Fresh (a.tag c t d)) :
    Feasible (a.clip c t d).s.g (a.clip c t d).shelf.M :=
  Book.foldFeasible v.book prev f v.sparse fresh v.dual

#print axioms oldStem
#print axioms postBud
#print axioms fixedParent
#print axioms clippedLinks
#print axioms clippedDual
end ForestLine.Executable.Desk.LiveState
