import StencilPivotLane
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The WHILE traversal writes the common part on all N slots. The
unary pointer seek adds the missing Kronecker correction at precisely
one coordinate. No test of label equality or field-encoded index. -/
namespace StencilPivotPass
open Lean.Grind StencilCode StencilPivotScalar StencilPivotFrame StencilQuiet
  StencilPivotLane StencilShearModel ParityMachine
open StencilRelink (Buffer)
open RollCode (Tape)
open TensorBlocks (Table)
open FiveStore (Store)

variable {F : Type} [Field F] [DecidableEq F] {s : Store F} {t : Table}
  {x y z u : Tape F} {N w D : Nat} {col : Bool}

def cmd (t : Table) (col : Bool) :=
  (StencilPivotLane.cmd t col ;;ₜ StencilBump.cmd 26 22) ;;ₜ patch col
def fee (t : Table) (N w : Nat) := StencilPivotLane.fee t N w + (4*N+2) + 3

def result (s : Store F) (col : Bool) (x : Tape F) (i : Nat) :=
  if i=x.ix 22 then extra col (x.mem (x.ix 2))+value s col x i else value s col x i

structure Output (s : Store F) (col : Bool) (x y : Tape F) (N : Nat) : Prop
    extends Kept x y (x.ix 25) (x.ix 25+N) where
  d : y.ix 22=x.ix 22
  r : y.ix 23=x.ix 23
  target : y.ix 25=x.ix 25+N
  data : ∀ i, i<N → y.mem (x.ix 25+i)=result s col x i

omit [DecidableEq F] in
theorem finish (lo : 3≤x.ix 2) (hi : x.ix 2<x.ix 25) (hd : x.ix 22<N)
    (p : State s col x y N) (h : StencilBump.Result y z 26 (x.ix 22))
    (f : Written z u (z.ix 26) (extra col (z.mem (z.ix 2))+z.mem (z.ix 26))) :
    Output s col x u N := by
  have dest : z.ix 26=x.ix 25+x.ix 22 := by rw [h.value,p.origin]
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
  by_cases atD : i=x.ix 22
  · rw [if_pos atD,atD,←dest,f.value,h.mem,h.fixed 2 (by decide) (by decide),
      p.toKept.inv hi lo,dest,p.data _ hd]
  rw [if_neg atD,f.far _ (by omega) (by omega),h.mem,p.data _ lt]

theorem run (col : Bool) (b : Buffer t s N w D x) (room : N≤64*w*w)
    (hi : x.ix 2<x.ix 25) (hd : x.ix 22<N) (hr : x.ix 23<N) :
    ∃ y, Runs (cmd t col) x y (fee t N w) ∧ Output s col x y N := by
  have lo := lowFront b
  obtain ⟨y,e,p⟩ := StencilPivotLane.run col b room hi hr
  obtain ⟨z,g,h⟩ := StencilBump.run (by decide : 26≠7) (by decide) (by decide) p.d
  have start : 3≤z.ix 2 := by rw [h.fixed 2 (by decide) (by decide),p.front];exact lo
  have addr : 3≤z.ix 26 := by rw [h.value,p.origin];omega
  obtain ⟨u,a,f⟩ := adjust col z addr start
  exact ⟨u,((e.seq g).seq a).mono (by unfold fee StencilBump.fee;omega),finish lo hi hd p h f⟩

omit [DecidableEq F] in
theorem left (s : Store F) (x : Tape F) (i : Nat) :
    result s false x i = FivePivot.left (FiveStore.eval s) (x.ix 22) (x.ix 23) i := by
  by_cases h : i=x.ix 22 <;>
    simp [result,extra,value,raw,entry,FivePivot.left,h] <;> grind

omit [DecidableEq F] in
theorem right (s : Store F) (x : Tape F) (i : Nat)
    (inv : x.mem (x.ix 2)=(FiveStore.eval s (x.ix 23) (x.ix 22))⁻¹) :
    result s true x i = FivePivot.right (FiveStore.eval s) (x.ix 23) (x.ix 22) i := by
  by_cases h : i=x.ix 22 <;>
    simp [result,extra,value,raw,entry,FivePivot.right,h,inv,Field.div_eq_mul_inv] <;> grind

#print axioms run
#print axioms left
#print axioms right
end StencilPivotPass
