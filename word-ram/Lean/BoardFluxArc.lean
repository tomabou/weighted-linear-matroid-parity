import BoardPageInverse
namespace PortChart.Exit
open Lean.Grind ParityBridge
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500
namespace Boundary.Flow
variable {F Q : Type} [Field F] [IntModule Q] [LE Q] [DecidableEq Q]
  [Std.IsLinearOrder Q] [OrderedAdd Q] [LT Q] [Std.LawfulOrderLT Q]
  {N : Nat→Nat→F} {x y t r a i j k : Nat} {S : Nat→Bool}
  {xs : List Nat} {d : Nat→Nat→Q} {p A : Nat→Q}
  {α : Nat→F}



def Tight (d : Nat→Nat→Q) (p : Nat→Q) (N : Nat→Nat→F) :=
  ∀x y,N x y≠0→d x y=p x+p y

def close (d : Nat→Nat→Q) (p : Nat→Q) (N : Nat→Nat→F) (x y : Nat) :=
  if d x y=p x+p y then N x y else 0

def angle (S : Nat→Bool) (N : Nat→Nat→F) (t r x y : Nat) :=
  if S y then 0 else N x t * N r y / N r t

def tilt (S : Nat→Bool) (N : Nat→Nat→F) (t r x y : Nat) :=
  N x y - angle S N t r x y - angle S N t r y x

def turn (d : Nat→Nat→Q) (p : Nat→Q) (S : Nat→Bool)
    (N : Nat→Nat→F) (t r : Nat) :=
  close d p (tilt S N t r)

theorem closed (d : Nat→Nat→Q) (p : Nat→Q) (N : Nat→Nat→F) :
    Tight d p (close d p N) := by
  intro x y ne
  unfold close at ne
  split at ne
  · assumption
  contradiction

structure Shape (d : Nat→Nat→Q) (p : Nat→Q) (S : Nat→Bool)
    (t r : Nat) : Prop where
  symm : ∀x y,d x y=d y x
  tri : ∀x y z,d x z≤d x y+d y z
  pivot : d t r=p t+p r
  linear : ∀y,S y=false → d y r=d y t+d t r

structure Ridge (d : Nat→Nat→Q) (p : Nat→Q) (xs : List Nat)
    (a : Nat) (h : Q) (α : Nat→F) : Prop where
  pay : ∀x∈xs,α x≠0 → d a x ≤ h-p x

variable {h : Q} (s : Shape d p S t r) (u : Tight d p N)
  (q : Ridge d p xs a h α) (m : x∈xs) (live : α x≠0)
  (fee : d a y=h+p y)

include s u q m live fee
theorem arc (nx : N x t≠0) (ny : N r y≠0) (off : S y=false) :
    d x y=p x+p y ∧ d a t=h+p t := by
  have e₀ := q.pay x m live
  have e₁ := u _ _ nx
  have e₂ := u _ _ ny
  have z := s.linear y off
  have p₀ := s.pivot
  have l := s.tri a x y
  have j₀ := s.tri x t y
  have l₀ := s.tri a x t
  have j₁ := s.tri a t y
  have e₃ := s.symm y r
  have e₄ := s.symm y t
  grind only

theorem last (ny : N y t≠0) (nx : N r x≠0) (off : S x=false) (out : S a=false) :
    d x y=p x+p y ∧ d a r=h+p r := by
  have e₀ := q.pay x m live
  have e₁ := u _ _ nx
  have e₂ := u _ _ ny
  have z := s.linear x off
  have p₀ := s.pivot
  have l := s.tri a x y
  have j₀ := s.tri x t y
  have l₀ := s.tri a x t
  have ar:=s.linear a out
  have by₀:=s.tri a t y
  have j₁ := s.tri a r y
  have j₂ := s.tri r t y
  have e₃ := s.symm x r
  have e₄ := s.symm y t
  have e₅ := s.symm t r
  grind only
end Boundary.Flow


#print axioms Boundary.Flow.last
end PortChart.Exit
