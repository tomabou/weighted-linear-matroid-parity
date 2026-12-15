import BoardFluxMix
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

variable {a' : Nat} {ys : List Nat} {h h' : Q} {β : Nat→F}



def Safe (d : Nat→Nat→Q) (p : Nat→Q) (a : Nat) (h : Q)
    (xs ys : List Nat) (α β : Nat→F) (N : Nat→Nat→F) (S : Nat→Bool) (t r : Nat) :=
  ∀ x∈xs,α x≠0→∀ y∈ys,β y≠0→angle S N t r x y≠0→
    d a t=h+p t→Orthogonal xs α N t

variable (c : Chord d p a a' h h' xs ys α β)
  (s : Shape d p S t r) (u : Tight d p N)

include c s u
theorem Chord.bind (mx:x∈xs) (nx:α x≠0) (my:y∈ys) (ny:β y≠0)
    (hit : angle S N t r x y≠0) :
    d x y=p x+p y ∧ d a t=h+p t := by
  obtain ⟨l,r₀,out⟩:=arcHit hit
  have eq : d a y=h+p y := by
    have := c.beyond my ny
    have := c.left.pay x mx nx
    have := c.tri a x y
    have := u _ _ l
    have := u _ _ r₀
    have := s.linear y out
    have := c.symm y r
    have := c.symm y t
    have := c.tri x t y
    have := s.pivot
    grind only
  exact arc s u c.left mx nx eq l r₀ out

theorem Chord.zero (safe : Safe d p a h xs ys α β N S t r) :
    mix xs ys α β (angle S N t r)=0 := by
  rw [mixSwap]
  apply zero_lin
  intro y my
  by_cases ny : β y=0
  · rw [ny];grind only
  have eq : lin xs (fun x=>α x*angle S N t r x y)=0 := by
    by_cases some : ∃x∈xs,α x≠0 ∧ angle S N t r x y≠0
    · obtain ⟨x,mx,nx,hit⟩:=some
      have ort := safe _ mx nx _ my ny hit (c.bind s u mx nx my ny hit).2
      unfold Orthogonal at ort
      have miss := Bool.eq_false_iff.mp (arcHit hit).2.2
      rw [show (fun i=>α i*angle S N t r i y)=(fun i=>(α i*N i t)*(N r y/N r t)) by
        funext i; rw [angle,ite_eq_right miss,Field.div_eq_mul_inv,Field.div_eq_mul_inv];grind only,
        lin_right _ _ _,ort]
      grind only
    apply zero_lin
    intro x mx
    by_cases e:α x=0
    · rw [e];grind only
    have z : angle S N t r x y=0 := Classical.byContradiction (fun nz=>some ⟨x,mx,e,nz⟩)
    rw [z];grind only
  rw [eq];grind only

theorem Chord.pull (safe : Safe d p a h xs ys α β N S t r)
    (back : Safe d p a' h' ys xs β α N S t r) :
    mix xs ys α β (turn d p S N t r)=mix xs ys α β N := by
  have same : mix xs ys α β (turn d p S N t r)=mix xs ys α β (tilt S N t r) := by
    apply mixCongr
    intro x mx nx y my ny
    unfold turn close
    split
    · rfl
    next no =>
      have vanish : N x y=0 := Classical.byContradiction (fun e=>no (u _ _ e))
      have value : angle S N t r x y=0 := Classical.byContradiction
        (fun hit=>no (c.bind s u mx nx my ny hit).1)
      have other : angle S N t r y x=0 := by
        apply Classical.byContradiction
        intro hit
        exact no (by rw [c.symm,(c.rev.bind s u my ny mx nx hit).1,AddCommMonoid.add_comm])
      rw [tilt,vanish,value,other];grind only
  rw [same]
  unfold tilt
  rw [mixSplit xs ys α β N (angle S N t r) (fun x y=>angle S N t r y x),
    c.zero s u safe,mixSwap xs ys α β (fun x y=>angle S N t r y x),c.rev.zero s u back]
  grind only
end Boundary.Flow


#print axioms Boundary.Flow.Chord.pull
end PortChart.Exit
