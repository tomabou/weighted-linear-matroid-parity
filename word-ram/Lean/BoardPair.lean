import BoardRise
/-! Discovery in an ordinary two-endpoint block.  The pair sum rather
than either endpoint height is sufficient; it is stable under any
earlier activation and under uniform time shifts while idle. -/
namespace ForestLine.Executable.Desk
open Lean.Grind ParityCode ParityPrice ParityGuard ParityPriceRead ForestChain
variable {F P : Type} {a : Desk F P} {x y i j : Nat}

def pairRoster (y : Nat) : Roster := ⟨y,[ForestLine.mate y]⟩
def growPair (a : Desk F P) (x y : Nat) := a.wake (pairRoster y) x y

variable [IntModule P] [LE P] {sc : Scalars P}

structure PairReady (a : Desk F P) (sc : Scalars P) (y : Nat) : Prop where
  axis : y ∈ a.shelf.axes
  mate : ForestLine.mate y ∈ a.shelf.axes
  line : a.s.g.block (ForestLine.mate y) = a.s.g.block y
  mem : y/2 ∈ a.s.ls
  owner : a.s.owner (y/2) = a.s.g.block y
  small : -2 ≤ a.s.sign (y/2) ∧ a.s.sign (y/2) ≤ 2 ∧ a.s.sign (y/2) ≠ 0
  price : Enc sc (a.s.g.h y + a.s.g.h (ForestLine.mate y))
    (ParityRoute.code (ParityGrowth.digit (y/2) (a.s.sign (y/2))) a.s.ls)

namespace PairReady
variable (h : a.PairReady sc y)
include h

theorem good : Good a.s.ls a.s.sign (a.s.Own (a.s.g.block y))
    (ParityGrowth.digit (y/2) (a.s.sign (y/2))) := by
  refine ⟨⟨y/2,by rw [ParityGrowth.digit,ite_eq_left rfl]; exact h.small.2.2⟩,?_,?_⟩
  · intro i ne
    have eq : i = y/2 := Classical.byContradiction (fun n => ne (ite_eq_right n))
    subst i
    exact ⟨h.owner,h.mem,ite_eq_left rfl⟩
  intro i
  rw [ParityGrowth.digit]; split
  · exact ⟨h.small.1,h.small.2.1⟩
  decide

def node (h : a.PairReady sc y) : Node Nat a.s.ls (a.s.Own (a.s.g.block y)) where
  live i := i = ForestLine.mate y
  tag _ := ParityGrowth.digit (y/2) (a.s.sign (y/2))
  good := fun _ _ => h.good.foot
  sep := fun _ _ eq eq' _ => eq.trans eq'.symm

theorem sleeping : a.Resting sc (pairRoster y) (a.s.g.block y) := by
  refine ⟨fun t => (ForestLine.partner y).2 (List.mem_singleton.mp t),
    ⟨_,List.mem_singleton_self _⟩,?_,⟨h.node,fun _ => List.mem_singleton.symm,
      fun _ _ => h.good,?_⟩⟩
  · rintro i (rfl|m)
    · exact ⟨h.axis,rfl⟩
    have e : i = ForestLine.mate y := List.mem_singleton.mp m
    rw [e]; exact ⟨h.mate,h.line⟩
  intro i hi
  change i = ForestLine.mate y at hi
  rw [hi,show a.s.g.h (ForestLine.mate y) - -a.s.g.h (pairRoster y).stem =
    a.s.g.h y + a.s.g.h (ForestLine.mate y) by simp only [pairRoster]; grind only]
  exact h.price

theorem afterWake (p : Roster) (i j : Nat) : (a.wake p i j).PairReady sc y :=
  ⟨h.axis,h.mate,h.line,h.mem,h.owner,h.small,h.price⟩

theorem afterBump (δ : Lex P) (idle : a.s.g.role y = .idle)
    (idleMate : a.s.g.role (ForestLine.mate y) = .idle) : (a.bump δ).PairReady sc y := by
  refine ⟨h.axis,h.mate,h.line,h.mem,h.owner,h.small,?_⟩
  simpa only [bump, Book.bump,advance,idle,idleMate,move] using h.price

end PairReady

theorem LiveState.growPair [Field F] (v : a.LiveState sc) (calm : a.s.Calm a.shelf.M)
    (e : a.Discovery x y) (h : a.PairReady sc y) : (a.growPair x y).LiveState sc :=
  v.wake calm e h.sleeping (.inl rfl)

#print axioms PairReady.sleeping
#print axioms PairReady.afterBump
#print axioms LiveState.growPair
end ForestLine.Executable.Desk
