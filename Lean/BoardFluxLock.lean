import BoardFluxCover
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



theorem closeLow (N : Nat→Nat→F) (d : Nat→Nat→Q) (p : Nat→Q)
    (van : N x y=0) : close d p N x y=0 := by
  unfold close
  split
  · exact van
  rfl

theorem closeHigh (N : Nat→Nat→F) (d : Nat→Nat→Q) (p : Nat→Q)
    (hit : close d p N x y≠0) : d x y=p x+p y ∧ N x y≠0 := by
  unfold close at hit
  split at hit
  · exact ⟨by assumption,hit⟩
  contradiction

theorem arcZero (h : N x t=0 ∨ N r y=0 ∨ S y=true) :
    angle S N t r x y=0 := by
  unfold angle
  split
  · rfl
  rw [Field.div_eq_mul_inv]
  grind only

theorem arcHit (h : angle S N t r x y≠0) :
    N x t≠0 ∧ N r y≠0 ∧ S y=false :=
  ⟨fun e=>h (arcZero (.inl e)),fun e=>h (arcZero (.inr (.inl e))),
    Bool.eq_false_iff.mpr (fun e=>h (arcZero (.inr (.inr e))))⟩

namespace Garden
variable {g : Garden} {l : Nat}

def Freeze (g : Garden) (x y : Nat) :=
  ∀i∈g.cuts,g.set i x=g.set i y ∧ x≠g.b i ∧ y≠g.b i

variable (q : Shell g N) (mi : i∈g.cuts) (ir : g.set i r=true)
  (rate : Shape d p (g.set i) (g.t i) r)

include q mi ir rate
theorem Shell.shift : Shell g (turn d p (g.set i) N (g.t i) r) := by
  constructor
  · intro x y
    unfold turn close
    rw [rate.symm x y,AddCommMonoid.add_comm (p x) (p y)]
    split
    · rw [tilt,tilt,q.sym x y];grind only
    rfl
  · intro k mk y off ne
    apply closeLow
    have zero : angle (g.set i) N (g.t i) r y (g.t k)=0 := by
      apply Classical.byContradiction
      intro act
      obtain ⟨hit,live,xo⟩:=arcHit act
      have ⟨_,outside,miss⟩ := reverseGap q mk mi ir (.inl ⟨off,ne⟩)
        (.inl (g.tip k mk)) xo hit
      exact live ((q.sym _ _).trans (q.front k mk r outside miss))
    rw [tilt,zero,arcZero (.inl (q.blank k mk i mi)),q.front k mk _ off ne]
    grind only
  intro k mk j mj
  apply closeLow
  rw [tilt,arcZero (.inl (q.blank k mk i mi)),arcZero (.inl (q.blank j mj i mi)),
    q.blank k mk j mj]
  grind only

omit ir in
theorem still (locked : g.Freeze x y) (eq : d x y=p x+p y) :
    turn d p (g.set i) N (g.t i) r x y=N x y := by
  rw [turn,close,ite_eq_left eq,tilt]
  obtain ⟨same,noX,noY⟩ := locked i mi
  cases on : g.set i x with
  | true =>
    rw [arcZero (.inr (.inr (same.symm.trans on))),arcZero (.inr (.inr on))]
    grind only
  | false =>
    have x₀ := (q.sym _ _).trans (q.front i mi x on noX)
    have y₀ := (q.sym _ _).trans (q.front i mi y (same.symm.trans on) noY)
    rw [arcZero (.inl x₀),arcZero (.inl y₀)]
    grind only

structure Line (g : Garden) (d : Nat→Nat→Q) (p : Nat→Q) (k : Nat) (h : Q)
    (xs : List Nat) (α : Nat→F) : Prop where
  key : k∈g.cuts
  support : ∀x∈xs,α x≠0→g.Wide k x
  ridge : Ridge d p xs (g.a k) h α

def Locked (g : Garden) (d : Nat→Nat→Q) (p : Nat→Q) (k : Nat) (h : Q)
    (xs : List Nat) (α : Nat→F) (N : Nat→Nat→F) :=
  ∀y,g.Away k y→d (g.a k) y=h+p y→Orthogonal xs α N y

variable {h : Q}
include q mi ir rate

theorem preserve (u : Tight d p N) (line : g.Line d p k h xs α)
    (old : g.Locked d p k h xs α N) :
    g.Locked d p k h xs α (turn d p (g.set i) N (g.t i) r) := by
  intro y away fee
  refine turnEq rate u q.sym line.ridge fee ?_ (old y away fee)
  refine ⟨old _ (.inr ⟨i,mi,rfl⟩),?_⟩
  rintro ⟨x,m,live,xo⟩ hit
  obtain ⟨outside,off,ne⟩:=reverseGap q line.key mi ir away (line.support x m live) xo hit
  exact ⟨outside _ (.inl (g.legacy k line.key)),
    fun _ mz nz=>outside _ (line.support _ mz nz),old _ (.inl ⟨off,ne⟩)⟩

end Garden
end Boundary.Flow


#print axioms Boundary.Flow.Garden.preserve
end PortChart.Exit
