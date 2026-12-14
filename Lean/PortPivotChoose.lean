import PortPivotBid

/-! An executable argmin over at most count u candidate minors. Optimality is against ALL nonsingular 2×2 minors, not a presumed event ordering. -/
set_option linter.deprecated false

namespace PortPivot
open PortEvent
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P} {i j : Nat}

variable {a b r s : Nat} {d : Bid}
variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]


def score (u : Input F P) (x : Ctrl F P) (d : Bid) : Lex P :=
  gap u x d.top d.line + gap u x d.mate d.line

def choose (u : Input F P) (x : Ctrl F P) :=
  ParityEnumerate.best (fun _ => true) (score u x) (book u)

structure Winner (u : Input F P) (x : Ctrl F P) (d : Bid) : Prop where
  offer : Offer u d.line d.top d.mate
  least : ∀ j a b, Minor u j a b → score u x d ≤ score u x ⟨j,a,b⟩

omit [Field F] [DecidableEq F] in
theorem gap_lt (p : Written sc u x (grand u)) (hr : r < u.m) (h : s < r) (j : Nat) :
    gap u x r j < gap u x s j := by
  have h₁ : count u+r < grand u := by unfold grand; omega
  have h₂ : count u+s < grand u := by unfold grand; omega
  have dl := lessDigit p h₁ (show count u+s < count u+r by omega)
  have same : (pairPrice x (count u+s)).main = (pairPrice x (count u+r)).main := by
    change x.value (slot _) = x.value (slot _)
    rw [(p _ h₁).1,(p _ h₂).1]
    unfold quote count
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  have smaller : pairPrice x (count u+s) < pairPrice x (count u+r) := by
    change _ ≤ _ ∧ ¬ _ ≤ _
    rw [ParityPrice.compare,ParityPrice.compare,same]
    change (_ ≤ _ ∧ (_ ≤ _ → digit x _ ≤ digit x _)) ∧ ¬(_ ≤ _ ∧ (_ ≤ _ → digit x _ ≤ digit x _))
    grind
  unfold gap
  grind

omit [Field F] [DecidableEq F] in
theorem gap_le (p : Written sc u x (grand u)) (hr : r < u.m) (h : s ≤ r) (j : Nat) :
    gap u x r j ≤ gap u x s j := by
  by_cases eq : s=r
  · rw [eq]; exact Std.le_refl _
  · exact (gap_lt p hr (by omega : s<r) j).1

omit [DecidableEq F] in
theorem Offer.cheapest (o : Offer u j a b) (p : Written sc u x (grand u)) (h : Minor u j r s) :
    score u x ⟨j,a,b⟩ ≤ score u x ⟨j,r,s⟩ := by
  change gap u x a j + gap u x b j ≤ gap u x r j + gap u x s j
  rcases o.dominates h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · have := gap_le p o.col h₁ j
    have := gap_le p o.row h₂ j
    grind
  · have := gap_le p o.col h₁ j
    have := gap_le p o.row h₂ j
    grind

theorem chosen (p : Written sc u x (grand u)) (pos : 0 < u.m) (even : u.m%2=0) :
    ∃ d, choose u x = some d ∧ Winner u x d := by
  have e := (penaltyOffer u (j:=u.g) (by unfold count;omega) (by omega)).toMinor
  have h : ParityEnumerate.BestSpec (fun _ => true) (score u x) (book u) (choose u x) :=
    ParityEnumerate.best_spec _ _ _
  cases c : choose u x with
  | none =>
    rw [c,ParityEnumerate.BestSpec] at h
    obtain ⟨_,_,mem,_⟩ := book_of_minor e
    exact False.elim (h _ mem rfl)
  | some d =>
    rw [c,ParityEnumerate.BestSpec] at h
    refine ⟨d,rfl,book_spec h.1,?_⟩
    intro j a b k
    obtain ⟨_,_,mem,o⟩ := book_of_minor k
    exact Std.IsPreorder.le_trans _ _ _ (h.2.2 _ mem rfl) (o.cheapest p k)

end PortPivot

