import ForestRun

/-!
Every newly attached parent arc remains a physical tight contact
through every later price movement and discovery before the next
collision. This assertion tracks actual endpoints, not only prices
on a projected submatrix.
-/
namespace ForestLine.Post
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ParityBud ParityGuard ForestLine.Executable
variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z} {q : Post w} {s a : Pulse P}
  {c : Choice} {e : Tick P} {b : Capture P} {i g j : Nat} {δ : Lex P}

structure Anchor (q : Post w) (s : Pulse P) (i g : Nat) : Prop where
  parent : i ∈ s.R
  child : mate g ∈ s.R
  hidden : g ∉ s.R
  settled : g/2 ∉ s.L
  external : ¬q.grouped g
  different : q.between i g
  touch : Touch q.table i g
  zero : s.h i + s.h g = 0

theorem anchor (m : q.Market s) (hit : q.Hit s i g) (hg : g/2 ∈ s.L) :
    q.Anchor (Executable.attach s g) i g := by
  obtain ⟨mem,ex⟩ := m.pattern.idle _ hg
  have freshBoth := fresh mem
  have no : g ∉ s.R := fun h => (m.pattern.axes _ h).2 hg
  refine ⟨List.mem_cons_of_mem _ hit.live,List.mem_cons_self,?_,?_,?_,
    hit.different,hit.tight.1,hit.height⟩
  · exact fun h => (List.mem_cons.mp h).elim (partner g).2 no
  · exact fun h => (m.pattern.nodup.mem_erase_iff.mp h).1 rfl
  exact fun h => (h.resolve_left ex).2.elim freshBoth.1 freshBoth.2

#print axioms anchor

namespace Anchor
variable (h : q.Anchor s i g)
include h

theorem tight (m : q.Market s) : (q.marketGraph s).edge i g := by
  refine ⟨h.touch,?_⟩
  have := m.geometry h.different
  have := h.zero
  grind

theorem later (hj : j/2 ∈ s.L) :
    q.Anchor (Executable.attach s j) i g := by
  refine ⟨List.mem_cons_of_mem _ h.parent,List.mem_cons_of_mem _ h.child,?_,
    fun m => h.settled (List.erase_subset m),h.external,h.different,h.touch,h.zero⟩
  intro m
  rcases List.mem_cons.mp m with eq|m
  · have same := (congrArg (fun k => k/2) eq).trans (partner j).1
    exact h.settled (same.symm ▸ hj)
  exact h.hidden m

theorem increased : q.Anchor (q.increase s δ) i g := by
  refine ⟨h.parent,h.child,h.hidden,h.settled,h.external,h.different,h.touch,?_⟩
  have a : q.duty (send s) s.L i = .plus := q.plusAt.mpr (.inl h.parent)
  have n : ¬q.positive (send s) g :=
    fun h' => (h'.resolve_left h.hidden).elim
      (fun m => h.external (.inl m)) (fun m => h.external (.inr ⟨m.1,.inl m.2⟩))
  have b : q.duty (send s) s.L g = .minus := by rw [duty,ite_eq_right n,ite_eq_right h.settled]
  change move _ (s.h i) δ + move _ (s.h g) δ = 0
  rw [a,b,move,move]
  have := h.zero
  grind

theorem trial {d : Option (Lex P)} (tr : q.Trial s d a) : q.Anchor a i g := by
  cases tr with
  | now => exact h
  | rise => exact h.increased

theorem through (tr : q.Trail s b) : q.Anchor b.state i g := by
  induction tr with
  | finish _ step _ _ => exact h.trial step
  | more _ step _ idle _ ih => exact ih ((h.trial step).later idle)
#print axioms tight
#print axioms later
#print axioms increased
#print axioms trial
#print axioms through

end Anchor
end ForestLine.Post
