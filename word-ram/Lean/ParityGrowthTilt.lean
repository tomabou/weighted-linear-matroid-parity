import ParityGrowthSolve

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
An invariant of the actual program. During a plain search no
vertex ever switches from sending to receiving or vice versa.
Before an ordinary line is reached, neither height has moved.
-/
namespace ParityGrowthTilt
open Lean.Grind ParityCode ParityPrice ParityGuard ParityGrowth ParityGrowthRun
  ParityPricePlain ParityCollision ParityGrowthSolve ParityEnumerate

variable {F P : Type} (u : Input F P) [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [Std.IsLinearOrder P] [OrderedAdd P]
  (sc : Scalars P) {t : ParityInit.Table Nat F} {s : State}
  {δ τ : Lex P} {h : Nat → Lex P} {z : Result P}

def pos (d : Role) (x y : Lex P) : Prop :=
  match d with
  | .idle => x = y
  | .plus => x ≤ y
  | .minus => y ≤ x

def Profile (t : ParityInit.Table Nat F) (h : Nat → Lex P) (s : State) :=
  ∀ x, pos ((frame u t.B h s).role x) (h x) ((ParityGrowthEvent.base u sc t.B).h x)

omit [DecidableLE P] [Field F] [DecidableEq F] [DecidableEq P] [OrderedAdd P] [IntModule P] in
theorem same (d : Role) (x : Lex P) : pos d x x := by
  cases d <;> rw [pos] <;> grind

omit [Field F] [DecidableEq F] [DecidableEq P] [OrderedAdd P] in
theorem start (t : ParityInit.Table Nat F) :
    Profile u sc t (ParityGrowthEvent.base u sc t.B).h ParityGrowth.start :=
  fun _ => same _ _

omit [DecidableLE P] [Field F] [DecidableEq F] [DecidableEq P] in
theorem change {x y : Lex P} {d : Role} (w : pos d x y) (nonneg : 0 ≤ δ) :
    pos d (move d x δ) y := by
  cases d <;> simp only [move,pos] at * <;> grind

omit [Field F] [DecidableEq F] [DecidableEq P] in
theorem update (w : Profile u sc t h s) (nonneg : 0 ≤ δ) :
    Profile u sc t (moved u t h s δ) s :=
  fun i => change (w i) nonneg

omit [Field F] [DecidableEq F] [DecidableEq P] [OrderedAdd P] in
theorem enter (w : Profile u sc t h s) (i j : Nat)
    (idle : (frame u t.B h s).role j = .idle) :
    Profile u sc t h (install s i j) := by
  intro x
  have old := w x
  by_cases eq : x/2 = j/2
  · have also : (frame u t.B h s).role x = .idle := by
      simp only [frame,eq] at idle ⊢
      grind
    rw [also,pos] at old
    rw [old]
    exact same _ _
  · have keep : (frame u t.B h (install s i j)).role x = (frame u t.B h s).role x := by
      simp [frame,install,eq]
    rw [keep]
    exact old

omit [LE P] [DecidableLE P] [Std.IsLinearOrder P] [OrderedAdd P] in
theorem target {i j : Nat} (e : ParityPriceScan.discover u t h τ s = some (i,j)) :
    (frame u t.B h s).role j = .idle := by
  obtain ⟨k,_,a⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some e)
  by_cases q : (frame u t.B h s).role k = .idle
  · cases m : ParityPriceScan.seek u t h s k with
    | none => simp [ParityPriceScan.incoming,q,m] at a
    | some x =>
      simp [ParityPriceScan.incoming,q,m] at a
      exact a.2 ▸ q
  · simp [ParityPriceScan.incoming,q] at a

omit [OrderedAdd P] in
theorem grow (w : Profile u sc t h s) (τ : Lex P) (n : Nat) :
    Profile u sc t h (ParityPriceScan.grow u t h τ n s) := by
  induction n generalizing s with
  | zero => exact w
  | succ n ih =>
    rw [ParityPriceScan.grow]
    split
    · exact w
    · split
      · exact w
      · rename_i i j e
        exact ih (enter u sc w i j (target u e))

omit [DecidableEq P] in
theorem nonnegative (e : ParityPriceClosed.step u sc t h s = some δ) : 0 ≤ δ := by
  have spec := best_spec (ParityPriceClosed.usable u t h s) (ParityPriceClosed.due u t h s)
    (ParityPriceRun.panel t)
  unfold ParityPriceClosed.step at e
  cases b : best (ParityPriceClosed.usable u t h s) (ParityPriceClosed.due u t h s)
      (ParityPriceRun.panel t) with
  | none => simp [b] at e
  | some p =>
    obtain ⟨i,j⟩ := p
    rw [b,Option.map_some] at e
    rw [b] at spec
    have hp := ((ParityPriceClosed.usable_iff u (t:=t) (h:=h) (s:=s) i j).mp spec.2.1).1.2.1
    have eq := halves sc (ParityPriceClosed.due u t h s (i,j))
    rw [Option.some.inj e] at eq
    unfold ParityPriceClosed.due at eq
    unfold deadline at eq
    dsimp only at eq
    split at eq <;> grind

theorem drive (w : Profile u sc t h s) (n : Nat)
    (out : ParityGrowthSolve.drive u sc t n h τ s = some z) :
    Profile u sc t z.h z.forest := by
  induction n generalizing s h τ with
  | zero => simp [ParityGrowthSolve.drive] at out
  | succ n ih =>
    rw [ParityGrowthSolve.drive] at out
    split at out
    · contradiction
    · rename_i d e
      have a := grow u sc (update u sc w (nonnegative u sc e)) (τ+d) (ids u).length
      dsimp only at out
      split at out
      · exact ih a out
      · cases out; exact a

omit [DecidableEq P] [Field F] [DecidableEq F] [Std.IsLinearOrder P] [OrderedAdd P] in
theorem together (B : List Nat) (i j : Nat) (eq : i/2 = j/2) (src : source B (i/2) = false) :
    (ParityGrowthEvent.base u sc B).h i = (ParityGrowthEvent.base u sc B).h j := by
  by_cases e : i = j
  · rw [e]
  have norm : i ∈ B ↔ j ∈ B := by
    generalize hi : i/2 = k at src
    rcases other hi (eq.symm.trans hi) e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp only [source,ParityDefect.single,pair] at src <;>
      by_cases a : 2*k ∈ B <;> by_cases b : 2*k+1 ∈ B <;> simp_all
  simp only [ParityGrowthEvent.base,ParityPriceDigits.initial,ParityDecode.signed,
    ParityDecode.cost,eq,norm]

variable [LT P] [Std.LawfulOrderLT P]

theorem tilt (even : u.m%2=0) (positive : 0 < ParityDefect.defect t.B (lines u))
    (v : ParityPriceEvent.Valid u sc t) (out : ParityGrowthSolve.run u sc t = some z) :
    ∀ x p, (frame u t.B z.h z.forest).role x = .plus →
      z.forest.parent (x/2) = some p → z.h x ≤ z.h (z.forest.gate (x/2)) := by
  obtain ⟨y,o,a⟩ := ParityGrowthSolve.complete u sc even positive v
  rw [out] at o
  cases o
  have prof := drive u sc (start u sc t) _ (τ:=0) out
  intro x p sx parent
  obtain ⟨hk,src,hy,_⟩ := a.law.ok _ _ parent
  have sy : (frame u t.B z.h z.forest).role (z.forest.gate (x/2)) = .minus := by
    simp [frame,hy,hk,src,parent]
  have l := prof x
  have r := prof (z.forest.gate (x/2))
  rw [sx,pos,together u sc _ _ _ hy.symm src] at l
  rw [sy,pos] at r
  grind

#print axioms same
#print axioms start
#print axioms change
#print axioms update
#print axioms enter
#print axioms target
#print axioms grow
#print axioms nonnegative
#print axioms drive
#print axioms together
#print axioms tilt
end ParityGrowthTilt
