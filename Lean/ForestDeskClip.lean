import ForestDeskLinks
import ForestDeskProbe
import ForestProtection

/-!
# Unconditional physical desk update on a computed common-root event

The current sender and receiver arrays may contain arbitrarily many
reversed candidates. The new gate is observed in the new shelf, all
old exterior parent entries are retained exactly where required,
and scanning the new sender array gives no collision. The ground
representation and data structure costs are separate assertions.
-/
namespace ForestLine.Executable.Desk.LiveState
open Lean.Grind ParityPrice ParityCode ParityGuard ParityUnits
variable {F P : Type} [Field F] [IntModule P] [LE P]
  {a : Desk F P} {sc : Scalars P} (v : a.LiveState sc)
  {u : Units a.s.g Nat} {c : Cutout} {x y i r z t d : Nat}
include v

theorem cleared (prev : u.prev = a.s.prev) (f : Fork u x y c)
    (fresh : a.shelf.Fresh (a.tag c t d)) (stem : a.s.before c = some z)
    (inside : a.s.g.block i ∈ c.keys a.s.g.block) (live : i ∈ a.shelf.axes) :
    ¬Touch (a.clip c t d).shelf.M z i := by
  have ⟨_,out,link⟩ := v.oldStem prev f stem
  have ext : (a.tag c t d).inside z = false := by simp [Desk.tag,Cutout.clip,out]
  exact Shelf.vanish v.sparse fresh stem (v.gated link) ext (Shelf.atBud ..)
    ((Shelf.inside fresh live).mpr inside)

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

omit v in
theorem idleOrigin (fresh : a.shelf.Fresh (a.tag c t d))
    (m : i ∈ (a.clip c t d).shelf.axes)
    (idle : (a.clip c t d).s.g.role i = .idle) :
    i ∈ a.shelf.axes ∧ a.s.g.role i = .idle ∧ ¬a.s.activeKey c (a.s.g.block i) ∧
    (a.clip c t d).s.g.block i = a.s.g.block i := by
  change (if i=t ∨ i=d then Role.minus else if a.s.activeKey c (a.s.g.block i) then
    if a.s.keep c i then .plus else .minus else a.s.g.role i) = .idle at idle
  have old : ¬(i=t ∨ i=d) := by intro h; rw [ite_eq_left h] at idle; contradiction
  rw [ite_eq_right old] at idle
  have out : ¬a.s.activeKey c (a.s.g.block i) := by
    intro v
    rw [ite_eq_left v] at idle
    split at idle <;> contradiction
  rw [ite_eq_right out] at idle
  have ax := (Shelf.axisRead (s:=a.shelf) (d:=a.tag c t d) (x:=i)).mp m
  have now := ax.resolve_right (fun z => old z.2)
  exact ⟨now,idle,out,(Book.oldAxis fresh now).2.trans (ite_eq_right out)⟩

theorem neutrals (plan : a.s.Plan c t d) (fresh : a.shelf.Fresh (a.tag c t d)) :
    (a.clip c t d).neutral := by
  intro i m e z sz eq
  obtain ⟨old,idle,out,key⟩ := idleOrigin fresh m e
  have prior := (plan.atOld v.book out z).mp ⟨sz,eq.trans key⟩
  exact v.idle _ old idle _ prior.1 prior.2

variable [DecidableEq F] [DecidableEq P] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P]

theorem clipped (prev : u.prev = a.s.prev) (depth : u.depth = a.s.depth)
    (f : Fork u x y c) (h : a.meet = some (x,y)) (fresh : a.shelf.Fresh (a.tag c t d)) :
    (a.clip c t d).LiveState sc ∧ (a.clip c t d).meet = none := by
  obtain ⟨strong,eq,_⟩ := v.found h
  have free := v.free fresh
  have plan := v.book.plan prev depth f free
  have book := v.book.rotate prev depth f eq free
  have calm : (a.clip c t d).s.Calm (a.clip c t d).shelf.M :=
    v.book.calm prev depth f strong.1 eq free (fun _ p _ k =>
      v.cleared prev f fresh p k.2.1 (v.bound _ k.1))
  have next : (a.clip c t d).LiveState sc :=
    ⟨Shelf.sparse v.sparse fresh,book,v.clippedLinks prev depth f fresh,v.bounds plan,
      calm.protectedSide book,v.clippedDual prev f fresh,v.marks plan f,v.neutrals plan fresh⟩
  exact ⟨next,next.exactMeet.mpr calm⟩

#print axioms cleared
#print axioms bounds
#print axioms marks
#print axioms idleOrigin
#print axioms neutrals
#print axioms clipped
end ForestLine.Executable.Desk.LiveState
