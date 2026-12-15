import PortPivotPanel

/-! Closed-form motion until the first augmentation. No choice of an earliest witness is assumed. Times and prices are in the original ordered additive group with only the supplied halving map. -/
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


variable {t : Lex P}

def clock (sc : Scalars P) (u : Input F P) (x : Ctrl F P) (d : Bid) : Lex P :=
  ParityPrice.half sc (score u x d)

def started (u : Input F P) (x : Ctrl F P) (t : Lex P) (j : Nat) :=
  Live u j (gate u j) ∧ gap u x (gate u j) j ≤ t

instance (u : Input F P) (x : Ctrl F P) (t : Lex P) (j : Nat) : Decidable (started u x t j) := by
  unfold started; infer_instance

def shift (u : Input F P) (x : Ctrl F P) (t : Lex P) (j : Nat) :=
  if started u x t j then t - gap u x (gate u j) j else 0

def leadCost (u : Input F P) (x : Ctrl F P) (t : Lex P) (j : Nat) :=
  pairPrice x j + shift u x t j

def trailCost (u : Input F P) (x : Ctrl F P) (t : Lex P) (j : Nat) :=
  pairPrice x j - shift u x t j

def rootCost (u : Input F P) (x : Ctrl F P) (t : Lex P) (i : Nat) :=
  pairPrice x (count u+i) + t

omit [Field F] [DecidableEq F] [LT P] [Std.LawfulOrderLT P] [DecidableLE P] [Std.IsLinearOrder P] [OrderedAdd P] in
theorem clock_eq (sc : Scalars P) (u : Input F P) (x : Ctrl F P) (d : Bid) :
    clock sc u x d + clock sc u x d = gap u x d.top d.line + gap u x d.mate d.line :=
  ParityPrice.halves _ _

omit [Field F] [DecidableEq F] in
theorem root_lt (p : Written sc u x (grand u)) (hr : r < u.m) (h : s < r) (t : Lex P) :
    rootCost u x t s < rootCost u x t r := by
  have l := gap_lt p hr h 0
  unfold gap at l
  unfold rootCost
  grind

omit [DecidableEq F] in
theorem Winner.strict (win : Winner u x d) (p : Written sc u x (grand u)) :
    gap u x d.top d.line < clock sc u x d ∧ clock sc u x d < gap u x d.mate d.line := by
  have h := gap_lt p win.offer.row win.offer.down d.line
  have e := clock_eq sc u x d
  grind

omit [DecidableEq F] in
theorem Winner.interval (win : Winner u x d) (h : Begin sc u x) (even : u.m%2=0) :
    0 < clock sc u x d := by
  have hp := positive h even win.offer.row win.offer.line
  have hl := (win.strict h.prices).1
  grind

omit [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P] in
theorem balance (u : Input F P) (x : Ctrl F P) (t : Lex P) (j : Nat) :
    leadCost u x t j + trailCost u x t j = pairPrice x j + pairPrice x j := by
  unfold leadCost trailCost; grind

omit [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P] in
theorem reached (h : Live u j (gate u j)) (e : gap u x (gate u j) j ≤ t) :
    leadCost u x t j = rootCost u x t (gate u j) := by
  rw [leadCost,shift,if_pos (show started u x t j from ⟨h,e⟩)]
  unfold rootCost gap
  grind

omit [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P] in
theorem idle (e : ¬ started u x t j) :
    leadCost u x t j = pairPrice x j ∧ trailCost u x t j = pairPrice x j := by
  rw [leadCost,trailCost,shift,if_neg e]
  grind

theorem lead_safe (p : Written sc u x (grand u)) (even : u.m%2=0) (hj : j < count u)
    (hi : i < u.m) (t : Lex P) (nz : V u j i ≠ 0) :
    rootCost u x t i ≤ leadCost u x t j ∧
      (rootCost u x t i = leadCost u x t j ↔ i = gate u j ∧ started u x t j) := by
  have l := lead_live even hj nz
  have g := gate_exists l hi
  have le := g.max _ hi l
  by_cases hit : started u x t j
  · rw [reached hit.1 hit.2]
    by_cases e : i = gate u j
    · rw [e]; exact ⟨Std.le_refl _,fun _ => ⟨rfl,hit⟩,fun _ => rfl⟩
    · have := root_lt p g.row (Nat.lt_of_le_of_ne le e) t
      grind
  · have ng : ¬gap u x (gate u j) j ≤ t := fun h => hit ⟨g.live,h⟩
    have lt := gap_le p g.row le j
    unfold gap at ng lt
    rw [(idle hit).1]
    unfold rootCost
    grind

theorem trail_safe (win : Winner u x d) (p : Written sc u x (grand u)) (even : u.m%2=0)
    (hj : j < count u) (hi : i < u.m) (ht : t ≤ clock sc u x d) (nz : W u j i ≠ 0) :
    rootCost u x t i ≤ trailCost u x t j ∧
    (rootCost u x t i = trailCost u x t j →
      t = clock sc u x d ∧ started u x t j ∧ i < gate u j ∧
      score u x d = score u x ⟨j,gate u j,i⟩) := by
  have k := trail_minor even hj hi nz
  have g := gate_exists (liveR k.nz) hi
  have dg := g.descend hi k.nz
  have strict := gap_lt p g.row dg j
  by_cases hit : started u x t j
  · have l := win.least _ _ _ k
    have clk : clock sc u x d + clock sc u x d = score u x d := clock_eq sc u x d
    have eq : score u x ⟨j,gate u j,i⟩ = gap u x (gate u j) j + gap u x i j := rfl
    rw [trailCost,shift,if_pos hit]
    unfold gap at eq ⊢
    unfold rootCost
    grind
  · have ng : ¬gap u x (gate u j) j ≤ t := fun h => hit ⟨g.live,h⟩
    unfold gap at ng strict
    rw [(idle hit).2]
    unfold rootCost
    grind

theorem Winner.tight (win : Winner u x d) (p : Written sc u x (grand u)) :
    started u x (clock sc u x d) d.line ∧
      rootCost u x (clock sc u x d) d.top = leadCost u x (clock sc u x d) d.line ∧
      rootCost u x (clock sc u x d) d.mate = trailCost u x (clock sc u x d) d.line := by
  have e := gate_of_top win.offer.top
  have act : started u x (clock sc u x d) d.line := by
    rw [started,e]
    exact ⟨win.offer.top.live,(win.strict p).1.1⟩
  have l := reached act.1 act.2
  rw [e] at l
  refine ⟨act,l.symm,?_⟩
  have sum := balance u x (clock sc u x d) d.line
  rw [← l.symm] at sum
  have eq := clock_eq sc u x d
  unfold gap at eq
  unfold rootCost at sum ⊢
  grind

end PortPivot

