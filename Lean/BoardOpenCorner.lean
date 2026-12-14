import BoardResidual
import ForestUnsealed
/-!
Every post-opening parent link is either the one new attachment or
an old link with a possibly redirected parent. The only overlap of two
tight linked parents with linked receivers is the new direct collision;
its physical determinant was established in BoardResidual. This yields
either full protection immediately or an actual admissible unary fold.
-/
namespace BoardCalendar
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable
  ParityBud RebuildGeometry RebuildLive RebuildBorderShape RebuildRetire
  RebuildBorder
open ForestLine (Touch)
open RebuildMove (bud tip)
open ForestLine.Executable.Book (reroute)
variable {F P : Type} [Field F] [IntModule P] {s : Log F P}
  {b : RebuildLive.State F (Lex P)} {i j k x g r e p y z u v : Nat} {m : k ∈ b.w.keys}
  {δ : Lex P} [LE P] {sc : Scalars P}

def Exterior (s : Log F P) (d y z : Nat) (δ : Lex P) :=
    s.desk.s.g.block z ≠ s.desk.s.g.block d ∧
    s.desk.s.g.role z = .minus ∧ s.desk.s.g.role y = .plus ∧
    (s.desk.bump δ).s.g.h y + (s.desk.bump δ).s.g.h z = 0

def Aperture (s : Log F P) (d r e p u z : Nat) (δ : Lex P) :=
  (u = r ∧ z = e) ∨
    ∃ y, u = reroute d p y ∧ Exterior s d y z δ

def Square (M : Nat → Nat → F) (u v i j : Nat) :=
  cross M v j * cross M u i ≠ cross M v u * cross M j i

theorem Square.swap {M : Nat → Nat → F} (h : Square M u v i j) : Square M v u j i := by
  unfold Square
  have comm (x y : F) : x * y = y * x := by grind
  rw [cross_swap M u v,cross_swap M i j,comm (cross M u i)]
  exact h

namespace Break
variable (a : Break s b k r g m sc δ)
  (arm : Relay s b k r e p m δ)
include a arm

theorem classify (active : (openOne s b k m e p δ).s.g.role i = .plus)
    (pa : (openOne s b k m e p δ).s.prev (s.desk.s.g.block i) = some u) :
    Aperture s (bud b.w k) r e p u ((openOne s b k m e p δ).s.entry i) δ := by
  let d := bud b.w k
  by_cases eq : s.desk.s.g.block i = s.desk.s.g.block d
  · rw [eq] at pa
    have next : r = u := Option.some.inj ((a.port arm).next.symm.trans pa)
    refine .inl ⟨next.symm,?_⟩
    change (if s.desk.s.g.block i = s.desk.s.g.block d then e else _) = _
    rw [ite_eq_left eq]
  have old : s.desk.s.g.role i = .plus :=
    (Book.Lace.away (e:=e) (p:=p) (a:=(s.desk.bump δ).s) eq).1.symm.trans active
  change (s.desk.s.prev (s.desk.s.g.block i)).map (reroute d p) = some u at pa
  obtain ⟨q,pq,rfl⟩ := Option.map_eq_some_iff.mp pa
  have name := (a.old.book.entrance old pq).2
  change Aperture _ _ _ _ _ _
    (if s.desk.s.g.block i = s.desk.s.g.block d then e else _) _
  rw [ite_eq_right eq]
  exact .inr ⟨q,rfl,fun h => eq (name.symm.trans h),
    receiverMinus a.old old pq,(a.old.book.parent _ _ old pq).1,
    (a.current.book.parent _ _ old pq).2.2.2⟩

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem oneInside (pick : SafeChoice b k r g e p m)
    (old : Exterior s (bud b.w k) y z δ)
    (eq : (s.desk.bump δ).s.g.h r + (s.desk.bump δ).s.g.h (reroute (bud b.w k) p y) = 0)
    (hit : Touch (retired b k m).M r (reroute (bud b.w k) p y))
    (gates : Touch (retired b k m).M e z) :
    (openOne s b k m e p δ).Direct p r ∧
      Square (retired b k m).M r (reroute (bud b.w k) p y) e z := by
  have link := a.port arm
  obtain ⟨off,down,plus,fee⟩ := old
  have tie := eq
  rw [(link.name y).2] at tie
  have square := a.cornerStep arm pick off down plus fee tie gates hit
  have ded := (a.coincident arm off down plus fee tie gates).1
  have same : reroute (bud b.w k) p y = p := by rw [reroute,ite_eq_left ded]
  rw [same] at hit eq
  refine ⟨⟨link.plus,?_,eq,hit⟩,?_⟩
  · change ((s.desk.bump δ).s.lace (bud b.w k) e p).prev
      ((s.desk.bump δ).s.g.block p) = some r
    rw [link.output]
    exact link.next
  · unfold Square
    have comm (x y : F) : x * y = y * x := by grind
    rw [cross_swap _ _ r,cross_swap _ z e,comm (cross _ _ z)]
    exact square

theorem resolve (pick : SafeChoice b k r g e p m)
    (l : Aperture s (bud b.w k) r e p u i δ)
    (q : Aperture s (bud b.w k) r e p v j δ)
    (apart : s.desk.s.g.block i ≠ s.desk.s.g.block j)
    (eq : (s.desk.bump δ).s.g.h u + (s.desk.bump δ).s.g.h v = 0)
    (hit : Touch (retired b k m).M u v)
    (gates : Touch (retired b k m).M i j) :
    (openOne s b k m e p δ).Direct p r ∧ Square (retired b k m).M u v i j := by
  rcases l with ⟨rfl,rfl⟩ | ⟨y,rfl,yl⟩ <;>
    rcases q with ⟨eqv,eqj⟩ | ⟨z,eqv,zr⟩
  · exact False.elim (apart (congrArg _ eqj.symm))
  · subst v
    exact a.oneInside arm pick zr eq hit gates
  · subst v j
    obtain ⟨dt,sq⟩ := a.oneInside arm pick yl
      ((AddCommMonoid.add_comm _ _).trans eq) hit.symm gates.symm
    exact ⟨dt,sq.swap⟩
  · subst v
    have link := a.port arm
    rw [(link.name y).2,(link.name z).2] at eq
    obtain ⟨off,mi,_,ti⟩ := yl
    obtain ⟨other,mj,_,tj⟩ := zr
    exact False.elim (a.noOutside mi mj apart off other (by grind only) gates)

theorem complete (pick : SafeChoice b k r g e p m)
    (mi : (openOne s b k m e p δ).s.g.role i = .plus)
    (mj : (openOne s b k m e p δ).s.g.role j = .plus)
    (pi : (openOne s b k m e p δ).s.prev (s.desk.s.g.block i) = some u)
    (pj : (openOne s b k m e p δ).s.prev (s.desk.s.g.block j) = some v)
    (apart : s.desk.s.g.block i ≠ s.desk.s.g.block j)
    (eq : (s.desk.bump δ).s.g.h u + (s.desk.bump δ).s.g.h v = 0)
    (hit : Touch (retired b k m).M u v)
    (gates : Touch (retired b k m).M ((openOne s b k m e p δ).s.entry i)
      ((openOne s b k m e p δ).s.entry j)) :
    (openOne s b k m e p δ).Direct p r ∧ Square (retired b k m).M u v
      ((openOne s b k m e p δ).s.entry i) ((openOne s b k m e p δ).s.entry j) := by
  have cat := (a.port arm).catalogue
  have li := (cat.entrance mi pi).2
  have lj := (cat.entrance mj pj).2
  exact a.resolve arm pick (a.classify arm mi pi) (a.classify arm mj pj)
    (fun h => apart (li.symm.trans (h.trans lj))) eq hit gates

theorem unsealed (pick : SafeChoice b k r g e p m) :
    (openOne s b k m e p δ).Unsealed sc := by
  refine ⟨a.sparse,(a.port arm).catalogue,a.links arm,a.bounded arm,?_,
    a.feasible,a.marked arm,a.idle⟩
  intro i j u v mi mj pi pj ap _ eq hit gates
  exact (a.complete arm pick mi mj pi pj ap eq hit gates).2

theorem clear (pick : SafeChoice b k r g e p m)
    (no : ¬(openOne s b k m e p δ).Direct p r) :
    (openOne s b k m e p δ).LiveState sc := by
  have ok := a.unsealed arm pick
  refine ⟨ok.sparse,ok.book,ok.links,ok.bound,?_,ok.dual,ok.active,ok.idle⟩
  intro i j u v mi mj pi pj ap _ eq hit gates
  exact no (a.complete arm pick mi mj pi pj ap eq hit gates).1

#print axioms classify
#print axioms resolve
#print axioms complete
#print axioms unsealed
#print axioms clear
end Break
end BoardCalendar
