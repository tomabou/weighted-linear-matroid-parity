import ForestMarkGate

/-! Uniform introduction rule for a real line in an otherwise
arbitrary all-forward atlas. Its other active units can be large. -/
namespace ForestLine.Executable.Book
open Lean.Grind ParityPrice ParityCode ParityGuard ParityUnits ParitySenderTrack
  ParityExplore ForestChain ParityGrowth ParityGrowthSolve ParityPriceRead
variable {P : Type} {s : Book P} {k i x y r : Nat} {R B : List Nat}

structure Single (s : Book P) (B : List Nat) (k : Nat) : Prop where
  mem : k ∈ s.ls
  owner : s.owner k = k
  coeffOk : s.sign k = coeff B k
  root : s.prev k = none ↔ source B k = true
  actual : ∀ x, s.At k x → x/2 = k
  only : source B k = false → ∀ x y, s.At k x → s.At k y → x = y

namespace Single
variable (a : s.Single B k)
include a

theorem foot (on : s.At k i) : Foot s.ls (s.Own k) (ForestPlain.piece B i) := by
  have eq := a.actual _ on
  refine ⟨⟨_,ForestPlain.visible i⟩,?_,?_⟩
  · intro j ne
    have e : j = i/2 := Classical.byContradiction (fun m => ne (ite_eq_right m))
    rw [e,eq]
    exact ⟨a.owner,a.mem,rfl⟩
  intro j
  simp only [ForestPlain.piece,digit,ParityGrowth.sign]
  split <;> first | decide | (split <;> first | decide | (split <;> decide))

theorem agree (on : s.At k i) (other : s.At k y)
    (eq : ∀ j, ForestPlain.piece B i j = ForestPlain.piece B y j) : i = y := by
  by_cases e : source B k = true
  · have u := a.actual _ on
    have v := a.actual _ other
    apply sourceNe u v e
    simpa only [ForestPlain.piece,u,v,e,ite_true,digit] using eq k
  exact a.only (Bool.eq_false_iff.mpr e) _ _ on other

omit a in
def node (a : s.Single B k) : Node Nat s.ls (s.Own k) :=
  ⟨s.At k,ForestPlain.piece B,fun _ m => a.foot m,fun _ _ => a.agree⟩

theorem normal (ne : s.prev k ≠ none) : a.node.Normal s.sign := by
  have ns := Bool.eq_false_iff.mpr (mt a.root.mpr ne)
  intro x on
  have eq := a.actual _ on
  have m := a.foot on
  refine ⟨m.live,?_,m.small⟩
  intro j nz
  obtain ⟨h,mem,_⟩ := m.used j nz
  have e : j = x/2 := Classical.byContradiction (fun n => nz (ite_eq_right n))
  refine ⟨h,mem,?_⟩
  change ForestPlain.piece B x j = _
  simp only [ForestPlain.piece,e,eq,ns,Bool.false_eq_true,ite_false,digit,ite_true,a.coeffOk,coeff]

variable [IntModule P] [LE P] {sc : Scalars P}

theorem card (m : s.Enrollment R) (on : s.At k x)
    (price : ∀ i, s.At k i →
      Enc sc (s.g.h i - s.input (s.prev k)) (ParityRoute.code (ForestPlain.piece B i) s.ls)) :
    s.Card sc k :=
  m.fill (n:=a.node) on (fun _ z => z) (fun _ => Iff.rfl) price a.normal

#print axioms foot
#print axioms agree
#print axioms normal
#print axioms card

end Single
end ForestLine.Executable.Book
