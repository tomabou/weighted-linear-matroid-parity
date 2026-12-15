import BoardMixed
/-!
The only failing opposite-corner exclusion after an arbitrary internal
walk is the pair consisting of the entering parent and final endpoint.
That contact, when present, has a nonsingular corner. No assumption on
the number, orientation, or length of the exposed constituent edges.
-/
namespace BoardCalendar
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable
  RebuildGeometry RebuildLive RebuildRetire RebuildMachine RebuildBorderShape
  RebuildBorder RebuildDropDual RebuildGraftDual BoardWalk
open RebuildMove (bud tip)
open ForestLine (Touch)
open ForestLine.Executable.Book (reroute)
variable {F P : Type} [Field F] [IntModule P] {s : Log F P}
  {b : RebuildLive.State F (Lex P)} {i j k g r e p t d u v w x y : Nat} {m : k ∈ b.w.keys}
  {δ : Lex P} [LE P] {sc : Scalars P} {q : Tiles} {G : ParityBR.Graph Nat}
  {pool : Nat → Roster} {xs : Legs}

def Signal (a : Desk F P) (r p : Nat) :=
  a.s.g.h r + a.s.g.h p = 0 ∧ Touch a.shelf.M r p

namespace Thread
variable (h : Thread s b k g r m sc δ q pool e p xs)
  (a : Break s b k r g m sc δ) (lay : Inside q G b k g)
  (seq : Along q G pool g e p xs)
local notation "Z" => (s.openArm b k m δ q pool r p xs)
local notation "N" => (retired b k m)
local notation "A" => (s.desk.bump δ)
local notation "D" => (bud b.w k)

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  (ready : Partial (s.openArm b k m δ q pool r p xs).desk sc) (rig : Rigid q G b) (guards : RebuildGateGeometry.GateRule b.w b.M k)
include h a lay seq ready rig guards

theorem clash (left : Feed s q G D r e p δ u i) (right : Feed s q G D r e p δ v j)
    (pu : (Z).desk.s.g.role u = .plus) (pv : (Z).desk.s.g.role v = .plus)
    (ni : (Z).desk.s.g.role i ≠ .plus) (nj : (Z).desk.s.g.role j ≠ .plus)
    (far : (Z).desk.s.g.block u ≠ (Z).desk.s.g.block v)
    (apart : (Z).desk.s.g.block i ≠ (Z).desk.s.g.block j)
    (fee : (A).s.g.h u + (A).s.g.h v = 0)
    (cost : (A).s.g.h i + (A).s.g.h j = 0)
    (pp : Touch (N).M u v) (aa : Touch (N).M i j) :
    Signal (Z).desk r p ∧ Square (N).M u v i j := by
  rw [Signal,heights,matrix]
  cases left with
  | entry =>
    cases right with
    | entry => exact False.elim (apart rfl)
    | inside edge => exact False.elim (h.entryInner a lay seq ready edge pv fee pp)
    | remote wire =>
      obtain ⟨direct,square⟩ := a.oneInside h.arm h.choice wire fee pp aa
      exact ⟨⟨direct.tie,direct.hit⟩,square⟩
  | inside edge =>
    cases right with
    | entry => exact False.elim (h.entryInner a lay seq ready edge pu
        ((AddCommMonoid.add_comm _ _).trans fee) pp.symm)
    | inside other =>
      exact False.elim (a.noInternal lay rig guards edge other
        (fun eq => ni (eq.symm ▸ pv)) (distinct a lay edge.1 other.1 far)
        (distinct a lay edge.2.1 other.2.1 apart) fee cost pp aa)
    | remote wire =>
      exact False.elim (h.innerRemote a lay seq ready rig guards edge wire
        pu ni far fee cost pp aa)
  | remote wire =>
    cases right with
    | entry =>
      obtain ⟨direct,square⟩ := a.oneInside h.arm h.choice wire
        ((AddCommMonoid.add_comm _ _).trans fee) pp.symm aa.symm
      exact ⟨⟨direct.tie,direct.hit⟩,square.swap⟩
    | inside edge =>
      exact False.elim (h.innerRemote a lay seq ready rig guards edge wire pv nj
        (Ne.symm far) ((AddCommMonoid.add_comm _ _).trans fee)
        ((AddCommMonoid.add_comm _ _).trans cost) pp.symm aa.symm)
    | remote other =>
      have diff : s.desk.s.g.block i ≠ s.desk.s.g.block j := by
        rw [status,status,ite_eq_right wire.1,ite_eq_right other.1] at apart
        exact apart
      exact False.elim (a.noOutside wire.2.1 other.2.1 diff wire.1 other.1 cost aa)

theorem condition (mi : (Z).desk.s.g.role i = .plus) (mj : (Z).desk.s.g.role j = .plus)
    (pi : (Z).desk.s.prev ((Z).desk.s.g.block i) = some u)
    (pj : (Z).desk.s.prev ((Z).desk.s.g.block j) = some v)
    (ap : (Z).desk.s.g.block i ≠ (Z).desk.s.g.block j)
    (far : (Z).desk.s.g.block u ≠ (Z).desk.s.g.block v)
    (fee : (Z).desk.s.g.h u + (Z).desk.s.g.h v = 0)
    (pp : Touch (Z).desk.shelf.M u v)
    (aa : Touch (Z).desk.shelf.M ((Z).desk.s.entry i) ((Z).desk.s.entry j)) :
    Signal (Z).desk r p ∧ Square (Z).desk.shelf.M u v ((Z).desk.s.entry i) ((Z).desk.s.entry j) := by
  obtain ⟨pu,_,ni,ti⟩ := ready.book.parent _ _ mi pi
  obtain ⟨pv,_,nj,tj⟩ := ready.book.parent _ _ mj pj
  have li := (ready.book.entrance mi pi).2
  have lj := (ready.book.entrance mj pj).2
  rw [heights] at fee ti tj
  rw [matrix] at pp aa ⊢
  exact h.clash a lay seq ready rig guards (h.source a lay seq mi pi) (h.source a lay seq mj pj)
    pu pv ni nj far (fun e => ap (li.symm.trans (e.trans lj)))
    fee (by unfold Book.entry;grind only) pp aa

theorem unsealed : (Z).desk.Unsealed sc := by
  refine ⟨ready.sparse,ready.book,ready.links,ready.bound,?_,ready.dual,ready.active,ready.idle⟩
  intro i j u v mi mj pi pj ap far eq hit gates
  exact (h.condition a lay seq ready rig guards mi mj pi pj ap far eq hit gates).2

theorem clear (no : ¬Signal (Z).desk r p) : (Z).desk.LiveState sc := by
  refine ⟨ready.sparse,ready.book,ready.links,ready.bound,?_,ready.dual,ready.active,ready.idle⟩
  intro i j u v mi mj pi pj ap far eq hit gates
  exact no (h.condition a lay seq ready rig guards mi mj pi pj ap far eq hit gates).1

#print axioms clash
#print axioms condition
#print axioms unsealed
#print axioms clear
end Thread
end BoardCalendar
