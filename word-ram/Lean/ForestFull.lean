import ForestDual

/-!
The scan uses only real sending axes. Nevertheless strict slack holds
on *all* inter-unit positive-positive and positive-neutral entries of
the resulting matrix, including tips and the hidden gate. Grouping is
given by the consumed real lines together with the new dummy pair.
-/
namespace ForestLine
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ParityPricePlain ParityPriceMotion ParityBud ParityProgressNext
  ParityTight ParityProgressWitness ParityShieldPort
variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z} {x y : Nat}

namespace Post
variable (q : Post w) {R : Nat → Prop} {L : List Nat}

def grouped (x : Nat) : Prop :=
  q.lines (x/2) ∨ (q.parent ≠ none ∧ (x = tip u ∨ x = bud u))
def between (x y : Nat) : Prop :=
  x/2 ≠ y/2 ∧ ¬(q.grouped x ∧ q.grouped y)
def positive (R : Nat → Prop) (x : Nat) : Prop :=
  R x ∨ q.lines (x/2) ∨ (q.parent ≠ none ∧ x = tip u)

theorem keep (run : q.Reach R L) : ∀ x, q.initial x → R x := by
  induction run with
  | start => exact fun _ h => h
  | add _ _ _ _ ih => exact fun _ h => .inl (ih _ h)

theorem outsideTip (v : ParityPriceEvent.Valid u sc t) (px : q.parent ≠ none)
    (e : Touch q.table (tip u) y) : q.grouped y := by
  rcases (q.border v px).2.1 _ e with rfl|h
  · exact .inr ⟨px,.inr rfl⟩
  exact .inl h

theorem outsideReal (v : ParityPriceEvent.Valid u sc t)
    (run : q.Reach R L) (px : q.positive R x)
    (d : q.between x y) (e : Touch q.table x y) : x/2 ∈ ids u := by
  rcases px with sx|ix|⟨np,rfl⟩
  · exact (active run _ sx).1
  · exact (q.reached _ ix).1
  exact (d.2 ⟨.inr ⟨np,.inl rfl⟩,q.outsideTip v np e⟩).elim

theorem outsideSender (v : ParityPriceEvent.Valid u sc t)
    (run : q.Reach R L) (px : q.positive R x) (hy : y/2 ∈ ids u)
    (d : q.between x y) (e : Touch q.table x y) : R x := by
  rcases px with sx|ix|⟨np,rfl⟩
  · exact sx
  · apply q.keep run
    left
    exact (q.exactLive _).mpr ⟨ix,fun pg =>
      q.hiddenGate v pg hy (fun h => d.2 ⟨.inl ix,.inl h⟩) e.symm⟩
  exact (d.2 ⟨.inr ⟨np,.inl rfl⟩,q.outsideTip v np e⟩).elim

theorem strict (v : ParityPriceEvent.Valid u sc t) (ok : Prepared q)
    (run : q.Reach R L) (endScan : q.Closed R L)
    (px : q.positive R x) (py : q.positive R y ∨ y/2 ∈ L)
    (d : q.between x y) (e : Touch q.table x y) :
    sep q.zone (rate z) (keys u t) x y < q.signed x + q.signed y := by
  have h := q.feasible v ok _ _ e
  have rev : q.between y x := ⟨d.1.symm,fun w => d.2 w.symm⟩
  have hx := q.outsideReal v run px d e
  have hy := py.elim (fun p => q.outsideReal v run p rev e.symm)
    (fun m => (passive run _ m).1)
  have sx := q.outsideSender v run px hy d e
  have no : ¬q.tightEdge x y := by
    rcases py with pos|idle
    · exact endScan.clear _ _ sx (q.outsideSender v run pos hx rev e.symm)
        (fun same => (same.resolve_left d.1).elim (fun a b => d.2 ⟨.inl a,.inl b⟩))
    exact endScan.done _ _ sx idle
  have notZero : z.h x + z.h y ≠ 0 := fun eq => no ⟨q.oldEdge v hx hy e,eq⟩
  rw [q.chargeEq,separated d.1,signed,signed,q.oldHeight hx,q.oldHeight hy] at h ⊢
  grind

def Strict (R : Nat → Prop) (L : List Nat) :=
  ∀ x y, q.positive R x → (q.positive R y ∨ y/2 ∈ L) → q.between x y →
    Touch q.table x y → sep q.zone (rate z) (keys u t) x y < q.signed x + q.signed y

theorem atStop (v : ParityPriceEvent.Valid u sc t) (ok : Prepared q) :
    q.Strict (fun x => x ∈ q.result.1) q.result.2 :=
  fun _ _ => q.strict v ok (q.finish v).1 (q.finish v).2.2

#print axioms keep
#print axioms outsideTip
#print axioms outsideReal
#print axioms outsideSender
#print axioms strict
#print axioms atStop

end Post
end ForestLine
