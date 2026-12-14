import StencilClipBuild

/-! A same-slot rank-one edit uses the masked source lane on one side and
the unmasked pivot lane on the other; neither lane receives the extra
border unit used by insertion. The orientation selects the mask polarity. -/
namespace StencilGaugeLane
open Lean.Grind StencilCode StencilPivotFrame StencilQuiet ParityMachine
open StencilRelink (Buffer)
open RollCode (Tape)
open TensorBlocks (Table)
open FiveStore (Store)
open StencilClipLane (Bits)

variable {F : Type} [Field F] [DecidableEq F] {s : Store F} {t : Table}
  {x y : Tape F} {N w D : Nat} {H : Nat→Bool}

def flags (H : Nat→Bool) (rev : Bool) (i : Nat) := if rev then !(H i) else H i

def cmd (t : Table) (rev col : Bool) :=
  if rev=col then StencilClipLane.cmd t col col else StencilPivotLane.cmd t col

def value (s : Store F) (H : Nat→Bool) (rev col : Bool) (x : Tape F) (j : Nat) :=
  if rev=col then StencilClipLane.value s (flags H rev) col col x j
  else StencilPivotLane.value s col x j

structure Lane (s : Store F) (H : Nat→Bool) (rev col : Bool) (x y : Tape F) (N : Nat) : Prop
    extends Kept x y (x.ix 25) (x.ix 25+N) where
  d : y.ix 22=x.ix 22
  r : y.ix 23=x.ix 23
  target : y.ix 25=x.ix 25+N
  data : ∀ i,i<N→ y.mem (x.ix 25+i)=value s H rev col x i

theorem fee (t : Table) (N w : Nat) :
    StencilPivotLane.fee t N w ≤ StencilClipLane.fee t N w := by
  unfold StencilPivotLane.fee StencilClipLane.fee
  have le : StencilPivotLane.bodyFee t w+2 ≤ StencilClipLane.bodyFee t w+2 := by
    unfold StencilPivotLane.bodyFee StencilClipLane.bodyFee
    omega
  have := Nat.mul_le_mul_left N le
  omega

theorem run (rev col : Bool) (bits : Bits x N (flags H rev)) (b : Buffer t s N w D x)
    (room : N≤64*w*w) (hi : x.ix 2<x.ix 25) (hr : x.ix 23<N) :
    ∃ y,Runs (cmd t rev col) x y (StencilClipLane.fee t N w) ∧ Lane s H rev col x y N := by
  by_cases e : rev=col
  · obtain ⟨z,g,p⟩ := StencilClipLane.run col col bits b room hi hr
    rw [cmd,ite_eq_left e]
    exact ⟨z,g,p.toKept,p.d,p.r,p.target,by simp only [value,ite_eq_left e];exact p.data⟩
  obtain ⟨z,g,p⟩ := StencilPivotLane.run col b room hi hr
  rw [cmd,ite_eq_right e]
  exact ⟨z,g.mono (fee t N w),p.toKept,p.d,p.r,p.target,by simp only [value,ite_eq_right e];exact p.data⟩

#print axioms run
end StencilGaugeLane
