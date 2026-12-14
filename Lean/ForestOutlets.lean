import ForestApplyAgain

/-!
An old meeting either becomes internal, or one old endpoint is the
new parent and the other lies inside. In that case the explicit
pivot has just erased their entry. Newly exposed sending points
are precisely old receiving gates with a parent also inside.
-/
namespace ForestLine.Executable
open Lean.Grind ParityGuard ParitySenderTrack ParityGrowthFork ParityUnits
  ParityCode ParityPrice ParityGrowthSolve
variable {Q : Type} {g : Frame Nat Nat Q} {b : Units g Nat}
  {x y : Nat} {c : Cutout}

theorem Fork.outlets (h : Fork b x y c) (ne : g.block x ≠ g.block y) :
    (g.block x ∈ c.keys g.block ∧ g.block y ∈ c.keys g.block) ∨
    (g.block x ∈ c.keys g.block ∧ c.parent g.block b.prev = some y) ∨
    (g.block y ∈ c.keys g.block ∧ c.parent g.block b.prev = some x) := by
  have hx : g.block x ∈ c.keys g.block ∨ c.parent g.block b.prev = some x := by
    rcases endpoint h.left with e|m
    · by_cases eq : c.i = c.j
      · exact .inr (by rw [Cutout.parent,ite_eq_left eq,e])
      exact .inl (by simp [Cutout.keys,eq,e])
    by_cases eq : c.i = c.j <;> exact .inl (by simp [Cutout.keys,eq,m])
  have hy : g.block y ∈ c.keys g.block ∨ c.parent g.block b.prev = some y := by
    rcases endpoint h.right with e|m
    · by_cases eq : c.i = c.j
      · exact .inr (by rw [Cutout.parent,ite_eq_left eq,e,eq])
      exact .inl (by simp [Cutout.keys,eq,e,h.share])
    by_cases eq : c.i = c.j <;> exact .inl (by simp [Cutout.keys,eq,m])
  rcases hx with mx|px
  · exact hy.imp (fun my => ⟨mx,my⟩) (fun py => .inl ⟨mx,py⟩)
  rcases hy with my|py
  · exact .inr (.inr ⟨my,px⟩)
  have xy := Option.some.inj (px.symm.trans py)
  exact False.elim (ne (congrArg g.block xy))

#print axioms Fork.outlets

namespace Ticket
variable {F P : Type} [IntModule P] [DecidableEq P] (e : Ticket F P) (u : Input F P)

def exposeGate (l : Nat) : Option Nat :=
  let c := select u e.z
  match c.prev u e.t e.b.state l with
  | none => none
  | some r =>
    if c.blockAt u r ∈ e.groups u then some (Choice.gateAt u e.b.state l)
    else none

def extended := e.b.state.R ++ (e.groups u).filterMap (e.exposeGate u)

theorem retained : e.b.state.R ⊆ e.extended u := fun _ m => List.mem_append_left _ m

#print axioms retained

end Ticket
end ForestLine.Executable
