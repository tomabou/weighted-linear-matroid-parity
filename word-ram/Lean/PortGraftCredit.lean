import PortBufferLedger
import StencilGraft
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Prefix inversion for the *actual* sparse store. In particular, a valid
transcript with one appended graft cannot require a separate pivot or
success hypothesis at instruction replay. Both edit count and target
multiplicity are charged on extension, not on a subsequent flush.
-/
namespace PortGraftCredit
open Lean.Grind PortPrefix PortBill PortRankLedger FiveStoreBudget
open FiveStore (Store Op initial)
open StencilGraft (op)
open PhaseMachine (Bill)

variable {F P : Type} [Field F] [DecidableEq F]
  {s t z : Store F} {o : Op F} {xs : List (Op F)} {b k j m n c d r : Nat}
  {before after : Book F P} {bill : Bill} {H : List Nat} {col : Bool}

theorem invert (prior : run b s xs=some (t,k)) (ok : run b s (xs++[o])=some (z,j)) :
    ∃ u, FiveStore.step t o = some u := by
  induction xs generalizing s k j with
  | nil =>
    rw [run] at prior
    cases prior
    cases h : FiveStore.step t o with
    | none => simp [run,tick,h] at ok
    | some u => exact ⟨u,rfl⟩
  | cons e es ih =>
    rw [run] at prior
    rw [List.cons_append,run] at ok
    cases a : tick b s e with
    | none => rw [a] at prior; contradiction
    | some q =>
      rw [a,Option.bind_some] at prior ok
      cases p : run b q.1 es with
      | none => rw [p] at prior;contradiction
      | some h =>
        rw [p,Option.map_some] at prior
        cases prior
        cases g : run b q.1 (es++[o]) with
        | none => rw [g] at ok;contradiction
        | some h =>
          rw [g,Option.map_some] at ok
          cases ok
          exact ih p g

omit [Field F] [DecidableEq F] in
theorem touch (col : Bool) (d r : Nat) (H : List Nat) :
    FiveBill.cells (op F col d r H) = H.length+1 := by cases col <;> rfl

theorem noRotate (small : FiveStore.width s<b)
    (success : FiveStore.step s (op F col d r H)=some z) :
    tick b s (op F col d r H)=some (z,0) := by
  have paid := step_budget success
  have zero : credit (op F col d r H)=0 := by cases col <;> rfl
  have clean : force (op F col d r H)=0 := by cases col <;> rfl
  rw [zero] at paid
  rw [tick,success,Option.map_some,rotate,if_neg (by omega),clean]

theorem money {price l : Nat} (hc : price≤c) (pos : 0<price) (hn : 0<n)
    (h : l+2≤bill.scan) (deg R : Nat) :
    1+(l+1)*(price*FiveBound.width n) ≤ cost bill (PortFuel.prices n c deg R) := by
  have high : price≤PortAdaptive.factor c deg n :=
    Nat.le_trans hc (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))
  have low : (l+2)*FiveBound.width n ≤ cost bill (rent n R) := by
    have f := Nat.mul_le_mul_right (FiveBound.width n) h
    simp only [cost,Bill.price,rent]
    omega
  have area := Nat.mul_pos pos (FiveBound.width_pos hn)
  rw [PortFuel.scale]
  apply Nat.le_trans _ (Nat.mul_le_mul high low)
  rw [Nat.mul_left_comm price (l+2),Nat.succ_mul (l+1)]
  omega

variable [IntModule P] [LE P] [DecidableLE P] [DecidableEq P]

theorem success (h : Added n before after s o) (ok : Certified m n after) :
    ∃ u, FiveStore.step s o = some u := by
  obtain ⟨_,e⟩ := ok.stored
  rw [←h.start,h.edit] at e
  exact invert h.prior e

theorem found (hn : 0<n) (h : Added n before after s (op F col d r H))
    (ok : Certified m n after) :
    ∃ u, FiveStore.step s (op F col d r H)=some u ∧
      tick (FiveBound.width n) s (op F col d r H)=some (u,0) ∧
      after.resets=before.resets ∧
      run (FiveBound.width n) (initial after.initial) after.log.edits=some (u,after.resets) ∧
      FiveStore.eval u=after.log.edits.foldl FiveStore.dense after.initial := by
  obtain ⟨u,g⟩ := success h ok
  have a := noRotate (h.small hn) g
  have e := h.resets ok a
  have k := h.result a
  rw [←e] at k
  exact ⟨u,g,a,e,k,by simpa only [FiveStore.initial_exact] using exact_run k⟩

variable [Std.IsLinearOrder P] [OrderedAdd P]

omit [DecidableEq P] in
theorem due (h : Added n before after s o) (grows : Extends before after)
    (mode : Billed n before after bill) : FiveBill.cells o+1≤bill.scan := by
  have out : FiveScanCost.total before.log.outer ≤ FiveScanCost.total after.log.outer :=
    sum_more _ grows.outer
  have inn : FiveScanCost.total before.log.inner ≤ FiveScanCost.total after.log.inner :=
    sum_more _ grows.inner
  have read := grows.reads.length_le
  have count := Nat.mul_le_mul_left (physical n)
    (Nat.add_le_add grows.outer.length_le grows.inner.length_le)
  have cells : FiveBill.touches after.log.edits=FiveBill.touches before.log.edits+FiveBill.cells o := by
    simp [h.edit,FiveBill.touches]
  rcases mode with b | b <;> rw [b] <;>
    simp only [diff,spent,tab,invoice,visits,cells] <;>
    simp only [h.edit,List.length_append,List.length_cons,List.length_nil] <;> omega

omit [DecidableEq P] in
theorem invoiceGraft (h : Added n before after s (op F col d r H)) (grows : Extends before after)
    (mode : Billed n before after bill) : H.length+2≤bill.scan := by
  have z := due h grows mode
  rw [touch] at z
  exact z

#print axioms invert
#print axioms noRotate
#print axioms money
#print axioms success
#print axioms found
#print axioms due
#print axioms invoiceGraft
end PortGraftCredit
