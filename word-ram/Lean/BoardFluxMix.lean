import BoardFluxGuard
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



def mix (xs ys : List Nat) (α β : Nat→F) (N : Nat→Nat→F) :=
  lin xs (fun x=>α x*lin ys (fun y=>β y * N x y))

theorem mixZero (point : ∀ x∈xs,α x≠0→∀ y∈ys,β y≠0→N x y=0) :
    mix xs ys α β N=0 := by
  apply zero_lin
  intro x mx
  by_cases e:α x=0
  · rw [e];grind only
  have z : lin ys (fun y=>β y*N x y)=0 := by
    apply zero_lin
    intro y my
    by_cases f:β y=0
    · rw [f];grind only
    rw [point x mx e y my f];grind only
  rw [z];grind only

theorem mixCongr {M : Nat→Nat→F} (point :
    ∀x∈xs,α x≠0→∀y∈ys,β y≠0→N x y=M x y) :
    mix xs ys α β N=mix xs ys α β M := by
  apply congr_lin
  intro x mx
  by_cases e:α x=0
  · rw [e];grind only
  apply congrArg (α x*·)
  apply congr_lin
  intro y my
  by_cases f:β y=0
  · rw [f];grind only
  rw [point _ mx e _ my f]

theorem mixSwap (xs ys : List Nat) (α β : Nat→F) (N : Nat→Nat→F) :
    mix xs ys α β N=mix ys xs β α (fun y x=>N x y) := by
  unfold mix
  have u : lin xs (fun x=>α x*lin ys (fun y=>β y*N x y))=
      lin xs (fun x=>lin ys (fun y=>α x * (β y * N x y))) :=
    congr_lin _ (fun _ _=>(lin_left _ _ _).symm)
  rw [u,swap_lin xs ys (fun x y=>α x*(β y*N x y))]
  apply congr_lin
  intro y _
  rw [←lin_left _ _ _]
  exact congr_lin _ (fun _ _=>by grind only)

theorem mixSplit (xs ys : List Nat) (α β : Nat→F) (N X Y : Nat→Nat→F) :
    mix xs ys α β (fun x y=>N x y-X x y-Y x y)=
      mix xs ys α β N-mix xs ys α β X-mix xs ys α β Y := by
  unfold mix
  rw [←separate xs α (fun x=>lin ys (fun y=>β y*N x y))
    (fun x=>lin ys (fun y=>β y*X x y)) (fun x=>lin ys (fun y=>β y*Y x y))]
  apply congr_lin
  intro x _
  rw [separate ys β (N x) (X x) (Y x)]

structure Chord (d : Nat→Nat→Q) (p : Nat→Q) (a a' : Nat) (h h' : Q)
    (xs ys : List Nat) (α β : Nat→F) : Prop where
  tri : ∀x y z,d x z≤d x y+d y z
  symm : ∀x y,d x y=d y x
  fee : d a a'=h+h'
  left : Ridge d p xs a h α
  right : Ridge d p ys a' h' β

variable (c : Chord d p a a' h h' xs ys α β)

include c
theorem Chord.rev : Chord d p a' a h' h ys xs β α :=
  ⟨c.tri,c.symm,by rw [c.symm,c.fee,AddCommMonoid.add_comm],c.right,c.left⟩

theorem Chord.beyond (my:y∈ys) (ny:β y≠0) : h+p y≤d a y := by
  have := c.tri a y a'
  have := c.right.pay y my ny
  have := c.symm y a'
  have := c.fee
  grind only

theorem Chord.low (mx:x∈xs) (nx:α x≠0) (my:y∈ys) (ny:β y≠0) :
    p x+p y≤d x y := by
  have := c.beyond my ny
  have := c.left.pay x mx nx
  have := c.tri a x y
  grind only

theorem Chord.seedEq (M : Nat→Nat→F) (bound : ∀x y,M x y≠0→d x y≤p x+p y) :
    mix xs ys α β (close d p M)=mix xs ys α β M := by
  apply mixCongr
  intro x mx nx y my ny
  rw [close]
  split
  · rfl
  next miss =>
    exact Eq.symm (Classical.byContradiction (fun m=>miss
      (Std.le_antisymm (bound _ _ m) (c.low mx nx my ny))))
end Boundary.Flow


#print axioms Boundary.Flow.Chord.seedEq
end PortChart.Exit
