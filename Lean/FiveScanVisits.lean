import FiveScanFast

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Count one visit per visited tree node for cursor operations. Each
visit performs a bounded number of comparisons and persistent joins.
These counts do not include sorting or client and field work. -/
namespace FiveScanVisits
open FiveScanIndex
variable {V K : Type} [DecidableEq K] (f : V → K)

def cutLow (p : V → Bool) : Tree V K → Tree V K × Nat
  | .nil => (.nil,0)
  | .node _ l x r =>
    if p x then
      let z := cutLow p l
      (join f z.1 x r,z.2+1)
    else
      let z := cutLow p r
      (z.1,z.2+1)

def cutHigh (p : V → Bool) : Tree V K → Tree V K × Nat
  | .nil => (.nil,0)
  | .node _ l x r =>
    if p x then
      let z := cutHigh p r
      (join f l x z.1,z.2+1)
    else
      let z := cutHigh p l
      (z.1,z.2+1)

def advance (k : K) : Tree V K → (Option V × Tree V K) × Nat
  | .nil => ((none,.nil),0)
  | .node _ l x r =>
    if same k l then
      if f x = k then
        let z := advance k r
        (z.1,z.2+1)
      else ((some x,r),1)
    else
      let z := advance k l
      ((z.1.1,join f z.1.2 x r),z.2+1)

theorem first (p : V → Bool) (t : Tree V K) :
    (cutLow f p t).1 = lower f p t ∧ (cutLow f p t).2 ≤ depth t ∧
      depth (lower f p t) ≤ depth t := by
  induction t with
  | nil => exact ⟨rfl,Nat.le_refl _,Nat.le_refl _⟩
  | node _ l x r il ir =>
    by_cases h : p x = true <;> simp only [cutLow,lower,h,if_true,if_false,
      il.1,ir.1,join,depth,Bool.false_eq_true] <;> simp only [true_and] <;> omega

theorem last (p : V → Bool) (t : Tree V K) :
    (cutHigh f p t).1 = upper f p t ∧ (cutHigh f p t).2 ≤ depth t := by
  induction t with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | node _ l x r il ir =>
    by_cases h : p x = true <;> simp [cutHigh,upper,h,il.1,ir.1,depth] <;> omega

theorem step (k : K) (t : Tree V K) :
    (advance f k t).1 = extract f k t ∧ (advance f k t).2 ≤ depth t := by
  induction t with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | node _ l x r il ir =>
    by_cases same' : same k l = true
    · by_cases hx : f x = k <;> simp [advance,extract,same',hx,ir.1,depth] <;> omega
    · simp [advance,extract,same',il.1,depth]; omega

theorem lane {n : Nat} (d : Index f n) (lo hi : V → Bool) :
    let z := cutLow f lo d.t
    let w := cutHigh f hi z.1
    w.1 = upper f hi (lower f lo d.t) ∧ z.2+w.2 ≤ 2*n := by
  obtain ⟨e,a,b⟩ := first f lo d.t
  obtain ⟨u,v⟩ := last f hi (lower f lo d.t)
  have := d.bound
  simp only [e,u,true_and]
  omega

theorem probe {n : Nat} (d : Index f n) (k : K) :
    (advance f k d.t).1 = extract f k d.t ∧ (advance f k d.t).2 ≤ n :=
  ⟨(step f k d.t).1,Nat.le_trans (step f k d.t).2 d.bound⟩

#print axioms first
#print axioms last
#print axioms step
#print axioms lane
#print axioms probe
end FiveScanVisits
