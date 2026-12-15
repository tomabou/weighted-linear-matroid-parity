import StencilClipPatch
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The full pass writes the scaled or negated masked lane and then
installs the signed unit at the physical fresh row/column. -/
namespace StencilClipPass
open Lean.Grind StencilCode StencilPivotScalar StencilPivotFrame StencilQuiet
  StencilClipLane StencilShearModel ParityMachine
open StencilClipPatch (slot sign base Cursor)
open StencilRelink (Buffer)
open RollCode (Tape)
open TensorBlocks (Table)
open FiveStore (Store)

variable {F : Type} [Field F] [DecidableEq F] {s : Store F} {t : Table}
  {x y z u : Tape F} {N w D : Nat} {col scale : Bool} {H : Nat→Bool}

def cmd (t : Table) (col scale : Bool) :=
  (StencilClipLane.cmd t col scale ;;ₜ StencilClipPatch.cmd col) ;;ₜ StencilClipPatch.signed scale
def fee (t : Table) (N w : Nat) := StencilClipLane.fee t N w + (8*N+6) + 4

def result (s : Store F) (H : Nat→Bool) (col scale : Bool) (x : Tape F) (i : Nat) :=
  if i=x.ix (slot col) then sign F scale else value s H col scale x i

structure Output (s : Store F) (H : Nat→Bool) (col scale : Bool) (x y : Tape F) (N : Nat) : Prop
    extends Kept x y (x.ix 25) (x.ix 25+N) where
  d : y.ix 22=x.ix 22
  r : y.ix 23=x.ix 23
  target : y.ix 25=x.ix 25+N
  data : ∀ i, i<N → y.mem (x.ix 25+i)=result s H col scale x i

theorem slotFixed (c : Bool) : Fixed (slot c) := by cases c <;> unfold Fixed slot <;> decide

omit [DecidableEq F] in
theorem finish (lo : 3≤x.ix 2) (hi : x.ix 2<x.ix 25) (hd : x.ix (slot col)<N)
    (atBase : x.ix 25=base x col)
    (p : State s H col scale x y N) (h : Cursor y z col)
    (f : Written z u (z.ix 26) (sign F scale)) :
    Output s H col scale x u N := by
  have same : base y col=base x col := by
    unfold base
    rw [p.front,p.fixed 1 (by unfold Fixed;decide)]
  have dest : z.ix 26=x.ix 25+x.ix (slot col) := by
    rw [h.value,same,p.fixed _ (slotFixed col),atBase]
  have eq (k : Nat) (a : k≠7) (b : k≠10) (c : k≠26) : u.ix k=y.ix k :=
    (f.fixed _ b).trans (h.fixed _ a c)
  refine ⟨⟨?_,?_⟩,(eq 22 (by decide) (by decide) (by decide)).trans p.d,
    (eq 23 (by decide) (by decide) (by decide)).trans p.r,
    (eq 25 (by decide) (by decide) (by decide)).trans p.target,?_⟩
  · intro k e
    have := e
    unfold Fixed at this
    exact (eq k (by omega) (by omega) (by omega)).trans (p.fixed _ e)
  · intro k l edge
    rw [f.far _ l (by omega),h.mem,p.old _ l edge]
  intro i lt
  unfold result
  by_cases fresh : i=x.ix (slot col)
  · rw [if_pos fresh,fresh,←dest,f.value]
  rw [if_neg fresh,f.far _ (by omega) (by omega),h.mem,p.data _ lt]

theorem run (col scale : Bool) (bits : Bits x N H) (b : Buffer t s N w D x)
    (room : N≤64*w*w) (hi : x.ix 2<x.ix 25) (hd : x.ix (slot col)<N)
    (hr : x.ix 23<N) (atBase : x.ix 25=base x col) :
    ∃ y, Runs (cmd t col scale) x y (fee t N w) ∧ Output s H col scale x y N := by
  have lo := lowFront b
  obtain ⟨y,e,p⟩ := StencilClipLane.run col scale bits b room hi hr
  have dim : y.ix 1=N := (p.fixed _ (by unfold Fixed;decide)).trans b.live.factors.dim
  obtain ⟨z,g,h⟩ := StencilClipPatch.run y col dim (by rw [p.fixed _ (slotFixed col)];exact hd)
  obtain ⟨u,a,f⟩ := StencilClipPatch.stamp z scale
  exact ⟨u,(e.seq g).seq a,finish lo hi hd atBase p h f⟩

#print axioms finish
#print axioms run
end StencilClipPass
