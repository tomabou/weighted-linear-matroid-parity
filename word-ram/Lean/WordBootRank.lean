import WordSourceBoot

/-! Sparse ranks for the initial physical pivot scan. The choice depends
on natural line and launch indices, not on constructing 32^index. -/
namespace WordBootRank
open Lean.Grind ParityCode ParityPrice PortEvent
open ParityPriceDigits (count)
open PortController (grand slot Written)
variable {F P : Type} [IntModule P] [LE P] [DecidableLE P] [LT P]
  [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {x : Ctrl F P}
  {i j k l : Nat}

def auxOrder (i j k l : Nat) : Prop := k<i ∨ i=k ∧ j≤l

theorem row_strict (w : Written sc u x (grand u))
    (hi : i<u.m) (hj : j<count u) (hl : l<count u) (row : k<i) :
    digit x j - digit x (count u+i) < digit x l - digit x (count u+k) := by
  have big : count u+i<grand u := by unfold grand; omega
  have z := dominate w big (a:=j) (b:=count u+k) (by omega) (by omega)
  have p := posDigit w (j:=l) (by unfold grand; omega)
  grind

theorem line_order (w : Written sc u x (grand u))
    (hj : j<count u) (hl : l<count u) :
    digit x j ≤ digit x l ↔ j≤l := by
  have gc : count u ≤ grand u := by unfold grand; omega
  constructor
  · intro h
    by_cases jle : j≤l
    · exact jle
    · have o := lessDigit w (show j<grand u by omega) (show l<j by omega)
      grind
  · intro h
    by_cases e : j=l
    · rw [e]; exact Std.le_refl _
    · have o := lessDigit w (show l<grand u by omega) (show j<l by omega)
      grind

theorem rank_exact (w : Written sc u x (grand u))
    (hi : i<u.m) (hj : j<count u) (hk : k<u.m) (hl : l<count u) :
    digit x j - digit x (count u+i) ≤ digit x l - digit x (count u+k) ↔
      auxOrder i j k l := by
  by_cases lt : k<i
  · have p := row_strict w hi hj hl lt
    have q : digit x j - digit x (count u+i) ≤ digit x l - digit x (count u+k) := by grind
    simp [auxOrder,lt,q]
  by_cases rev : i<k
  · have p := row_strict w hk hl hj rev
    have q : ¬digit x j - digit x (count u+i) ≤ digit x l - digit x (count u+k) := by grind
    simp [auxOrder,lt,q,show i≠k by omega]
  have eq : i=k := by omega
  subst k
  unfold auxOrder
  have e : digit x j-digit x (count u+i) ≤ digit x l-digit x (count u+i) ↔
      digit x j ≤ digit x l := by constructor <;> intro h <;> grind
  rw [e,line_order w hj hl]
  omega

theorem gap_rank (w : Written sc u x (grand u))
    (hi : i<u.m) (hj : j<count u) (hk : k<u.m) (hl : l<count u) :
    gap u x i j ≤ gap u x k l ↔
      (gap u x i j).main ≤ (gap u x k l).main ∧
        ((gap u x k l).main ≤ (gap u x i j).main → auxOrder i j k l) := by
  rw [ParityPrice.compare]
  change _ ∧ (_ → digit x j-digit x (count u+i) ≤ digit x l-digit x (count u+k)) ↔ _
  rw [rank_exact w hi hj hk hl]

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem launch_main (w : Written sc u x (grand u)) (hi : i<u.m) :
    x.value (slot (count u+i)) = sc.half (-(SinglePortStart.height u sc + SinglePortStart.height u sc)) := by
  rw [(w _ (by unfold grand; omega)).1,PortController.quote]
  rw [ite_eq_right (by unfold count; omega),ite_eq_right (by omega)]

/-- Exact old comparison at every real first-event cell. The two
launch primary payments cancel; only original padded line weights and
small natural rank indices affect the new branch. -/
theorem gap_index (w : Written sc u x (grand u))
    (hi : i<u.m) (hj : j<count u) (hk : k<u.m) (hl : l<count u) :
    gap u x i j ≤ gap u x k l ↔
      x.value (slot j) ≤ x.value (slot l) ∧
        (x.value (slot l) ≤ x.value (slot j) → auxOrder i j k l) := by
  rw [gap_rank w hi hj hk hl]
  change (_ - _ ≤ _ - _) ∧ ((_ - _ ≤ _ - _) → _) ↔ _
  simp only [PortEvent.pairPrice]
  rw [launch_main w hi,launch_main w hk]
  have eq (a b c : P) : a-c≤b-c ↔ a≤b := by constructor <;> intro h <;> grind
  rw [eq,eq]

theorem gap_inject (w : Written sc u x (grand u))
    (hi : i<u.m) (hj : j<count u) (hk : k<u.m) (hl : l<count u)
    (h : gap u x i j = gap u x k l) : i=k ∧ j=l := by
  have a := (gap_index w hi hj hk hl).mp (show gap u x i j ≤ gap u x k l by rw [h]; exact Std.le_refl _)
  have b := (gap_index w hk hl hi hj).mp (show gap u x k l ≤ gap u x i j by rw [h]; exact Std.le_refl _)
  have p := a.2 b.1
  have q := b.2 a.1
  unfold auxOrder at p q
  omega

#print axioms gap_index
#print axioms gap_inject
#print axioms gap_rank
end WordBootRank
