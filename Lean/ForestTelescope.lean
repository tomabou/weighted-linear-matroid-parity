import ForestStock
/-!
# Aggregate scans and matrix probes across arbitrary positive pulses

A whole call of the concrete same-price runner consumes at most its
net decrease of distinct waiting credits, plus exactly one final scan.
A positive movement supplies at most one extra credit; a retirement
is charged only for the newly exposed child block names. This avoids
multiplying the per-sweep idle bound by the number of clock events.
-/
namespace ForestLine.Executable.Frontline
open Lean.Grind ParityPrice ParityCode ParityGuard ParityUnits
variable {R F P : Type} {s t b : Frontline F P}
  [Field F] [IntModule P] [LE P] [DecidableEq F] [DecidableEq P]
  {sc : Scalars P} {A : R → Nat → F} {rs : List R} {xs : List Nat}
  [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem Ready.debit (v : s.Ready sc A rs xs) (e : s.next = some t) :
    t.desk.stock < s.desk.stock := by
  unfold next at e
  cases h : s.desk.meet with
  | none =>
    rw [h] at e
    cases q : s.desk.discover with
    | none => simp [q] at e
    | some p =>
      obtain ⟨i,j⟩ := p
      simp only [q,Option.some.injEq] at e
      subst t
      obtain ⟨_,_,idle,_,hit⟩ := v.live.discovered q
      exact s.desk.stockWake (s.pool j) i j (Shelf.places v.live.sparse hit).2 idle
  | some p =>
    obtain ⟨i,j⟩ := p
    rw [h] at e
    by_cases same : s.desk.ancestorAt i = s.desk.ancestorAt j
    · simp only [ite_eq_left same,Option.some.injEq] at e
      subst t
      exact Desk.stockJoin v.live v.side v.active h same
    simp [same] at e

theorem Ready.loopStock (v : s.Ready sc A rs xs) (n : Nat) :
    let z := loop n s
    z.scans + z.last.desk.stock ≤ s.desk.stock + 1 := by
  induction n generalizing s with
  | zero => simp [loop]
  | succ n ih =>
    rw [loop]
    cases e : s.next with
    | none => simp [Nat.add_comm]
    | some t =>
      have drop := v.debit e
      have rest := ih (v.step e).1
      dsimp only at rest ⊢
      omega

theorem Ready.scanStock (v : s.Ready sc A rs xs) :
    s.run.scans + s.run.last.desk.stock ≤ s.desk.stock + 1 :=
  v.loopStock _

/-- Operational trace. Between successive calls, role changes on
surviving coordinates may move jobs to active status. The `kids`
list contains only newly available idle keys. -/
inductive Stages (sc : Scalars P) (A : R → Nat → F) (rs : List R) (xs : List Nat) (W : Nat) :
    Frontline F P → Frontline F P → Nat → Nat → Nat → Nat → Prop
  | last {s : Frontline F P} (v : s.Ready sc A rs xs) (width : s.width ≤ W) :
      Stages sc A rs xs W s s.run.last 0 0 s.run.scans s.run.queries
  | pulse {s t b : Frontline F P} {n k scans probes : Nat}
      (v : s.Ready sc A rs xs) (width : s.width ≤ W)
      (kids : List Nat)
      (supply : ∀ j ∈ t.desk.waiting, j ∈ s.run.last.desk.waiting ∨ j ∈ kids)
      (rest : Stages sc A rs xs W t b n k scans probes) :
      Stages sc A rs xs W s b (n+1) (kids.length+k)
        (s.run.scans+scans) (s.run.queries+probes)

namespace Stages
variable {W pulses kids scans probes : Nat}
  (h : Stages sc A rs xs W s b pulses kids scans probes)
include h

theorem telescope :
    scans + b.desk.stock ≤ s.desk.stock + 1 + 2*pulses + 2*kids := by
  induction h with
  | last v _ => simpa only [Nat.mul_zero,Nat.add_zero] using v.scanStock
  | pulse v _ _ supply _ ih =>
    have cost := v.scanStock
    have new := Desk.released supply
    omega

theorem overall :
    scans ≤ 2*W + 2 + 2*pulses + 2*kids ∧
    probes ≤ scans * (5*W+2) := by
  have size : s.width ≤ W := by cases h <;> assumption
  have small : s.desk.stock ≤ 2*s.width+1 := s.desk.stockBound
  refine ⟨by have := h.telescope; omega,?_⟩
  clear size small
  induction h with
  | @last s v w =>
    have limit : s.desk.quota ≤ 2*s.width+1 := s.desk.limit
    exact Nat.le_trans v.runs.probes (Nat.mul_le_mul_left _ (by omega))
  | @pulse s _ _ _ _ _ _ v w _ _ _ ih =>
    have limit : s.desk.quota ≤ 2*s.width+1 := s.desk.limit
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.le_trans v.runs.probes (Nat.mul_le_mul_left _ (by omega))) ih

theorem capped (n : Nat) (maxP : pulses ≤ n) (maxK : kids ≤ n) :
    scans ≤ 2*W+2+4*n ∧ probes ≤ (2*W+2+4*n)*(5*W+2) := by
  obtain ⟨m,p⟩ := h.overall
  have bound : scans ≤ 2*W+2+4*n := by omega
  exact ⟨bound,Nat.le_trans p (Nat.mul_le_mul_right _ bound)⟩

#print axioms Ready.debit
#print axioms Ready.loopStock
#print axioms Ready.scanStock
#print axioms telescope
#print axioms overall
#print axioms capped
end Stages
end ForestLine.Executable.Frontline
