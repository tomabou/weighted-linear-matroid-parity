import ForestRanked
import ForestDynamic

/-!
The array lookup of a parent needs only the live sender list and
current true heights. Its result is the original physical parent:
the chronological witness gives existence, and auxiliary sender
injectivity gives uniqueness even after arbitrarily many dials.
-/
namespace ForestLine.Post
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ParityBud ParityGuard ForestLine.Executable
variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z} {q : Post w} {x y g i : Nat}
  {c : Choice} {s : Pulse P} {D : Nat → Nat}

namespace Chronicle
variable (ch : q.Chronicle c s)
include ch

theorem lookup (a : q.Anchor s i g) :
    s.R.find? (fun j => decide (s.h j + s.h g = 0)) = some i := by
  cases e : s.R.find? (fun j => decide (s.h j + s.h g = 0)) with
  | none => exact False.elim (List.find?_eq_none.mp e _ a.parent (decide_eq_true a.zero))
  | some j =>
    have v := List.find?_some e
    rw [decide_eq_true_eq] at v
    have same : s.h j = s.h i := by have := a.zero; grind
    exact congrArg some (ch.senderDistinct (List.mem_of_find?_eq_some e) a.parent
      (congrArg Lex.aux same))

theorem entrance (a : q.Anchor s i g) : Choice.gateAt u s (g/2) = g := by
  have m := (ch.market.pattern.axes _ a.child).1
  rw [(partner g).1] at m
  rw [Choice.gateAt,ite_eq_right (realId m)]
  have p := partner g
  split
  · next e =>
    have ne : 2*(g/2) ≠ g := fun eq => a.hidden (eq ▸ e)
    omega
  · next n =>
    have ne : 2*(g/2) ≠ mate g := fun eq => n (eq.symm ▸ a.child)
    omega

theorem parentOf (a : q.Anchor s i (mate x)) (ns : source t.B (x/2)=false) :
    c.prev u t s (x/2) = some i := by
  have m := (ch.market.pattern.axes _ a.child).1
  rw [twice] at m
  have gate := ch.entrance a
  rw [(partner x).1] at gate
  rw [Choice.prev,ite_eq_right (realId m),ite_eq_right (by rw [ns]; decide),gate]
  exact ch.lookup a

theorem ordinary (r : q.Ranked c s D) (x : Nat) (sx : x∈s.R)
    (ex : ¬q.lines (x/2)) (ns : source t.B (x/2)=false) :
    ∃ i, c.prev u t s (x/2) = some i ∧ q.Anchor s i (mate x) := by
  obtain ⟨i,a,_⟩ := r.ordinary x sx ex ns
  exact ⟨i,ch.parentOf a ns,a⟩

theorem prior (h : Readout c q) (r : q.Ranked c s D) (x y : Nat) (sx : x∈s.R)
    (e : c.prev u t s (c.blockAt u x) = some y) :
    y∈s.R ∧ D (c.blockAt u y) < D (c.blockAt u x) := by
  by_cases inc : q.lines (x/2)
  · rw [insideBlock h inc,parentAt] at e
    rw [insideBlock h inc]
    exact r.center _ e
  have hx := (ch.market.pattern.axes _ sx).1
  rw [outsideBlock h hx inc] at e ⊢
  cases ns : source t.B (x/2) with
  | true => rw [Choice.prev,ite_eq_right (realId hx),ite_eq_left ns] at e; contradiction
  | false =>
    obtain ⟨i,a,lt⟩ := r.ordinary x sx inc ns
    rw [ch.parentOf a ns] at e
    cases e
    exact ⟨a.parent,lt⟩

theorem rooted (h : Readout c q) (r : q.Ranked c s D) (sx : x∈s.R)
    (ex : ¬q.lines (x/2)) :
    c.prev u t s (c.blockAt u x) = none ↔ source t.B (x/2)=true := by
  have hx := (ch.market.pattern.axes _ sx).1
  rw [outsideBlock h hx ex]
  cases ns : source t.B (x/2) with
  | true => rw [Choice.prev,ite_eq_right (realId hx),ite_eq_left ns]; exact iff_of_true rfl rfl
  | false =>
    obtain ⟨i,e,_⟩ := ch.ordinary r x sx ex ns
    rw [e]
    simp

#print axioms lookup
#print axioms entrance
#print axioms parentOf
#print axioms ordinary
#print axioms prior
#print axioms rooted

end Chronicle
end ForestLine.Post
