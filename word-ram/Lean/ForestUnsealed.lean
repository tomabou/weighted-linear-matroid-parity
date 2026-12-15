import ForestStableCorner

/-!
# Physical clipping across a simultaneous tie and gate retirement

The input may have touching gates, provided the corresponding
determinant is nonzero, not merely that the old parent edges were
nonzero.  The output again satisfies the original stronger protection.
-/
namespace ForestLine.Executable.Desk.Unsealed
open Lean.Grind ParityPrice ParityCode ParityGuard ParityUnits ParitySenderTrack
  ParityGrowthFork
variable {F P : Type} [Field F] [IntModule P] [LE P]
  {a : Desk F P} {sc : Scalars P} (v : a.Unsealed sc)
  {u : Units a.s.g Nat} {c : Cutout} {x y i j r z t d : Nat}
include v
theorem live (m : a.s.g.role i = .plus) : i ∈ a.shelf.axes :=
  v.bound i (v.book.candidate m)

theorem free (fresh : a.shelf.Fresh (a.tag c t d)) : a.s.fresh t d :=
  ⟨Bool.eq_false_iff.mpr (fun m => fresh.1 (v.bound t m)),
    Bool.eq_false_iff.mpr (fun m => fresh.2.1 (v.bound d m)),fresh.2.2⟩

theorem receives (sx : a.s.g.role x = .plus)
    (e : a.s.prev (a.s.g.block x) = some r) :
    a.s.Passive a.shelf.axes (a.s.gate (a.s.g.block x)) ∧
    a.s.g.block (a.s.gate (a.s.g.block x)) = a.s.g.block x ∧
    a.s.g.h r + a.s.g.h (a.s.gate (a.s.g.block x)) = 0 := by
  have m := v.book.entrance sx e
  have pair := (v.book.parent x r sx e).2.2
  exact ⟨⟨v.bound _ m.1,.inl m.1,pair.1⟩,m.2,pair.2⟩

theorem across (off : Outside a.s.g i j) (e : Touch a.shelf.M i j) :
    0 ≤ a.s.g.h i + a.s.g.h j := by
  rcases e with l|r
  · exact v.dual i j off l
  rw [AddCommMonoid.add_comm]
  exact v.dual j i (Ne.symm off) r

theorem gated (z : Touch a.shelf.M i j) :
    ParityNonzero.edge a.shelf.M a.shelf.rows a.shelf.cols i j := by
  rcases z with l|r
  · exact .inl ⟨(v.sparse.2 i j l).1,(v.sparse.2 i j l).2,l⟩
  · exact .inr ⟨(v.sparse.2 j i r).1,(v.sparse.2 j i r).2,r⟩


theorem bounds (plan : a.s.Plan c t d) : (a.clip c t d).unrestricted := by
  intro i mi
  apply Shelf.axisRead.mpr
  by_cases eq : i = d
  · subst i
    have pr : a.s.before c ≠ none := by
      change (a.s.fold c t d).candidate d = true at mi
      simpa only [Book.fold,↓reduceIte,Option.isSome_iff_ne_none] using mi
    exact .inr ⟨pr,.inr rfl⟩
  exact .inl (v.bound _ (((plan.named eq).mp mi).elim And.left And.left))

theorem marks (plan : a.s.Plan c t d) (f : Fork u x y c) :
    (a.clip c t d).marked := by
  intro i mi
  change (a.s.fold c t d).candidate i = true at mi
  by_cases eq : i = d
  · subst i
    have keep := plan.keptPlus v.book f.root.1 f.root.2.1
    obtain ⟨live,center⟩ := (plan.atLeader v.book _).mpr keep
    exact ⟨_,live,center.trans (a.s.stemKey c t d).2.symm⟩
  rcases (plan.named eq).mp mi with k|⟨old,out⟩
  · exact ⟨i,(plan.plus v.book _).mpr (.inl k),rfl⟩
  obtain ⟨j,mj,eq'⟩ := v.active _ old
  obtain ⟨live,key⟩ := (plan.atOld v.book out j).mpr ⟨mj,eq'⟩
  exact ⟨_,live,key.trans ((plan.oldKey old).trans (ite_eq_right out)).symm⟩

theorem neutrals (plan : a.s.Plan c t d) (fresh : a.shelf.Fresh (a.tag c t d)) :
    (a.clip c t d).neutral := by
  intro i m e z sz eq
  obtain ⟨old,idle,out,key⟩ := LiveState.idleOrigin fresh m e
  have prior := (plan.atOld v.book out z).mp ⟨sz,eq.trans key⟩
  exact v.idle _ old idle _ prior.1 prior.2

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

theorem cleared (prev : u.prev = a.s.prev) (f : Fork u x y c)
    (fresh : a.shelf.Fresh (a.tag c t d)) (stem : a.s.before c = some z)
    (inside : a.s.g.block i ∈ c.keys a.s.g.block) (live : i ∈ a.shelf.axes) :
    ¬Touch (a.clip c t d).shelf.M z i := by
  have ⟨_,out,link⟩ := v.oldStem prev f stem
  have ext : (a.tag c t d).inside z = false := by simp [Desk.tag,Cutout.clip,out]
  exact Shelf.vanish v.sparse fresh stem (v.gated link) ext (Shelf.atBud ..)
    ((Shelf.inside fresh live).mpr inside)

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
  have det := v.corner i c.neck r z mi f.root.1 pi pz between line eq pivot.symm pair
  exact Shelf.cornerTouch v.sparse fresh stem on oj old (v.links _ _ f.root.1 pz) pair pivot det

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

variable [DecidableEq F] [DecidableEq P] [LT P] [Std.LawfulOrderLT P]

theorem clipped (prev : u.prev = a.s.prev) (depth : u.depth = a.s.depth)
    (f : Fork u x y c) (off : Outside a.s.g x y)
    (eq : a.s.g.h x + a.s.g.h y = 0) (fresh : a.shelf.Fresh (a.tag c t d)) :
    (a.clip c t d).LiveState sc ∧ (a.clip c t d).meet = none := by
  have free := v.free fresh
  have plan := v.book.plan prev depth f free
  have book := v.book.rotate prev depth f eq free
  have calm : (a.clip c t d).s.Calm (a.clip c t d).shelf.M :=
    v.book.calm prev depth f off eq free (fun _ p _ k =>
      v.cleared prev f fresh p k.2.1 (v.bound _ k.1))
  have next : (a.clip c t d).LiveState sc :=
    ⟨Shelf.sparse v.sparse fresh,book,v.clippedLinks prev depth f fresh,v.bounds plan,
      calm.protectedSide book,v.clippedDual prev f fresh,v.marks plan f,v.neutrals plan fresh⟩
  exact ⟨next,next.exactMeet.mpr calm⟩


omit [DecidableEq F] [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P]
    [OrderedAdd P] in
theorem unused : a.s.candidate a.vacant = false :=
  Bool.eq_false_iff.mpr (fun m => Nat.lt_irrefl _ (spareGt (v.bound _ m)))

noncomputable def family (v : a.Unsealed sc) : Units a.s.g Nat := v.book.units v.unused

def directCut (r y : Nat) : Cutout := ⟨r,r,[],[y]⟩

omit [DecidableEq F] [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P]
    [OrderedAdd P] in
theorem outer (p : a.Direct y r) : Outside a.s.g r y := by
  have lt := (v.book.parent _ _ p.plus p.parent).2.1
  intro h
  rw [h] at lt
  exact Nat.lt_irrefl _ lt

omit [DecidableEq F] [DecidableEq P] in
theorem unary (p : a.Direct y r) : Fork v.family r y (directCut r y) :=
  branch (.last (v.book.parent _ _ p.plus p.parent).1)
    (.next p.plus p.parent (.last p.plus)) rfl (v.outer p) (by simp)

theorem recover (p : a.Direct y r) (fresh : a.shelf.Fresh (a.tag (directCut r y) t d)) :
    let b := a.clip (directCut r y) t d
    b.LiveState sc ∧ b.meet = none :=
  v.clipped (u:=v.family) rfl rfl (v.unary p) (v.outer p) p.tie fresh

#print axioms live
#print axioms free
#print axioms receives
#print axioms across
#print axioms gated
#print axioms bounds
#print axioms marks
#print axioms neutrals
#print axioms oldStem
#print axioms postBud
#print axioms cleared
#print axioms fixedParent
#print axioms clippedLinks
#print axioms clippedDual
#print axioms clipped
#print axioms unused
#print axioms outer
#print axioms unary
#print axioms recover
end ForestLine.Executable.Desk.Unsealed
