import PortLaneColdTarget

/-! One extra prefix charged on the same transcript. No independent
fuel, no extra phase and no change to boundary or exit conditions. -/
namespace PortZeroJoin
open Lean.Grind ParityCode ParityRectRun PortChart
open PortNative (Interior)
open RollKernel (Recipe)
open PortTracked (body)
open PortPrefix (Book Certified Extends size diff spent)
open PortBill (cost)
open PortResidual (tariff)
open PortController (step)
set_option maxHeartbeats 1600000
variable {k c deg reject ret i j : Nat} {a : Recipe .rect (2*k) (4*k+1)} {price : Cmd}
  {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {M g back : Program} {u : Input F P} {sc : Scalars P} {x y : Ctrl F P} {v w : Book F P}

omit [LT P] [Std.LawfulOrderLT P] in
theorem prepend (h : Interior a price reject ret M g back sc u c deg)
    (hn : 0<u.n) (next : h.inside i w y)
    (cert : Certified u.m u.n w) (ex : Extends v w) (grew : size v<size w)
    (run : Segment (step (body a price reject ret M g back) sc u) x y j)
    (budget : j≤cost (diff (spent u.n w) (spent u.n v)) (tariff a c deg u.n)) :
    ∃ h' : Interior a price reject ret M g back sc u c deg, h'.inside i v x := by
  let openAt := fun l b z=>h.inside l b z ∨ l=i ∧ b=v ∧ z=x
  refine ⟨⟨h.boundary,openAt,?_,?_,h.stop⟩,Or.inr ⟨rfl,rfl,rfl⟩⟩
  · intro r s e
    obtain ⟨t,ok,member⟩ := h.enter r s e
    exact ⟨t,ok,Or.inl member⟩
  intro r old s ok member
  rcases member with prev|⟨rfl,rfl,rfl⟩
  · obtain ⟨t,l|r⟩ := h.advance r old s ok prev
    · obtain ⟨grow,advance⟩ := l
      obtain ⟨b,d,y,j,p,lim,q⟩ := advance.realize hn (Or.inl rfl) (Or.inl grow)
      exact ⟨t,.inl ⟨grow,.embedded b d p lim (Or.inl q)⟩⟩
    exact ⟨t,.inr r⟩
  exact ⟨w,.inl ⟨grew,.embedded cert ex run budget (Or.inl next)⟩⟩

#print axioms prepend
end PortZeroJoin
