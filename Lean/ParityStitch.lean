import ParityTwin

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
# Cut prices from a list of two-port children

At a child the left and right port prices sum to the price of the
chosen traversal. Along the chain only tight connectors are used. The
join between the two arms is an ordinary connector; reversing the right
arm does not change any of the required sums. All equations here are
on the doubled secondary coordinate of the local heights.
-/
namespace ParityStitch
open ParityChain ParityRoute
variable {V L : Type} {E : V → Prop} {a b : V} (c : Chain E a b L)

structure Track (h : V → Int) (root finish : Int) where
  l : Nat → V
  r : Nat → V
  start : l 0 = a
  stop : r c.last = b
  head : h a = -root
  tail : h b = -finish
  join : ∀ i, i < c.last → h (r i) + h (l (i+1)) = 0
  pass : ∀ i, i ≤ c.last → h (l i) + h (r i) = code (through c i) c.ls
  pair : ∀ y, E y →
    h y + h (if c.left y then l (c.idx y) else r (c.idx y)) = code (piece c y) c.ls

abbrev Segments (h : V → Int) (root : Int) := Track c h root root
variable {h : V → Int} {root : Int}
section OpenWalk
variable {finish : Int} (s : Track c h root finish)
def edge : Nat → Int
  | 0 => root
  | i+1 => h (s.r i)

theorem mate (i : Nat) (hi : i ≤ c.last) : edge c s i = -h (s.l i) := by
  cases i with
  | zero => rw [edge,s.start,s.head]; omega
  | succ j => have := s.join j hi; rw [edge]; omega

def assemble : Walk c h root finish where
  edge := edge c s
  beginAt := rfl
  endAt := by rw [edge,s.stop,s.tail]
  pass := by
    intro i hi
    rw [edge,mate c s i hi,←s.pass i hi]
    omega
  read := by
    intro y hy
    have hc := s.pair y hy
    rw [mate c s (c.idx y) (c.valid y hy),edge]
    cases hf : c.left y <;> simp [hf] at hc ⊢ <;> omega

end OpenWalk

variable (s : Segments c h root)
include s in
theorem two (y : V) (hy : E y) :
    h y = -root ↔ y = a ∨ y = b := by
  constructor
  · intro he
    exact two_only c (assemble c s) hy (he.trans s.head.symm) (s.head.trans s.tail.symm)
  · intro eq
    exact eq.elim (fun t => (congrArg h t).trans s.head) (fun t => (congrArg h t).trans s.tail)

include s in
theorem unique (x y g : V) (hx : E x) (hy : E y) (pick : g = a ∨ g = b)
    (nx : x ≠ g) (ny : y ≠ g) (eq : h x = h y) : x = y :=
  distinct c (assemble c s) hx hy eq (s.head.trans s.tail.symm) pick nx ny

#print axioms mate
#print axioms two
#print axioms unique
end ParityStitch
