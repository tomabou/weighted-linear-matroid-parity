import ForestFullFold

/-! Load the eligible names at an all-forward stage, including
precisely one entrance per non-root active key. No need to know
the supports or price certificates at load time. -/
namespace ForestLine.Executable.Book
open Lean.Grind ParityPrice ParityCode ParityGuard ParityUnits ParitySenderTrack
  ParityExplore ForestChain
variable {P : Type} {s : Book P} {k i x y r : Nat} {R : List Nat}

def enroll (s : Book P) (R : List Nat) (i : Nat) :=
  decide (i ∈ R) || R.any (fun x =>
    (s.prev (s.g.block x)).isSome && decide (s.gate (s.g.block x) = i))

def Enrollment (s : Book P) (R : List Nat) :=
  (∀ i, i∈R ↔ s.g.role i = .plus) ∧
    (∀ i, s.candidate i = s.enroll R i) ∧
      ∀ x r, s.g.role x = .plus → s.prev (s.g.block x) = some r →
        s.g.block (s.gate (s.g.block x)) = s.g.block x

namespace Enrollment
variable (m : s.Enrollment R)
include m

theorem named (i : Nat) :
    s.candidate i = true ↔ s.g.role i = .plus ∨
      ∃ x, s.g.role x = .plus ∧ s.prev (s.g.block x) ≠ none ∧ s.gate (s.g.block x) = i := by
  rw [m.2.1]
  simp only [enroll,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,Bool.and_eq_true,
    Option.isSome_iff_ne_none,m.1]

theorem ports (alive : s.At k y) (i : Nat) :
    s.Exposed k i ↔ s.At k i ∨ s.prev k ≠ none ∧ i = s.gate k := by
  rw [Exposed,m.named]
  constructor
  · rintro ⟨v,e⟩
    rcases v with a|⟨x,a,p,rfl⟩
    · exact .inl ⟨a,e⟩
    obtain ⟨r,b⟩ := Option.ne_none_iff_exists'.mp p
    rw [m.2.2 x r a b] at e
    rw [←e]
    exact .inr ⟨p,rfl⟩
  rintro (v|⟨p,rfl⟩)
  · exact ⟨.inl v.1,v.2⟩
  obtain ⟨r,b⟩ := Option.ne_none_iff_exists'.mp p
  have sy := alive.1
  rw [←alive.2] at p b ⊢
  exact ⟨.inr ⟨y,sy,p,rfl⟩,m.2.2 y r sy b⟩

variable [IntModule P] [LE P] {sc : Scalars P}

theorem fill {A : Nat → Prop} {n : Node Nat s.ls A} (alive : s.At k y)
    (sub : ∀ i, A i → s.Own k i) (on : ∀ i, n.live i ↔ s.At k i)
    (price : n.Price sc s.g.h (s.input (s.prev k)))
    (normal : s.prev k ≠ none → n.Normal s.sign) :
    s.Card sc k := by
  refine .inl ⟨n.region sub,on,?_,price,fun e => n.regionNormal sub (normal e)⟩
  intro i
  rw [m.ports alive]
  exact or_congr (on i).symm Iff.rfl

#print axioms named
#print axioms ports
#print axioms fill

end Enrollment
end ForestLine.Executable.Book
