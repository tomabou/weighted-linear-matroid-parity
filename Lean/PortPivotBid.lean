import PortPivotSpec

/-! One descending support scan per line, including the rank-zero and rank-one cases. -/
set_option linter.deprecated false

namespace PortPivot
open PortEvent
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F]
variable {u : Input F P} {x y z : Ctrl F P} {i j : Nat}


def last (f : Nat → Prop) [DecidablePred f] : Nat → Option Nat
  | 0 => none
  | k+1 => if f k then some k else last f k

def LastSpec (f : Nat → Prop) (n : Nat) : Option Nat → Prop
  | none => ∀ i < n, ¬f i
  | some a => a < n ∧ f a ∧ ∀ i < n, f i → i ≤ a

theorem last_spec (f : Nat → Prop) [DecidablePred f] (n : Nat) : LastSpec f n (last f n) := by
  induction n with
  | zero => simp [last,LastSpec]
  | succ n ih =>
    rw [last]
    split
    · exact ⟨Nat.lt_succ_self _,by assumption,fun _ h _ => Nat.le_of_lt_succ h⟩
    · cases h : last f n <;> rw [h] at ih <;> simp only [LastSpec] at ih ⊢ <;> grind

def sender (u : Input F P) (j : Nat) := last (Live u j) u.m
def gate (u : Input F P) (j : Nat) := (sender u j).getD 0
def follower (u : Input F P) (j a : Nat) := last (fun i => wedge u j a i ≠ 0) a

structure Bid where
  line : Nat
  top : Nat
  mate : Nat
  deriving DecidableEq

def bid (u : Input F P) (j : Nat) : Option Bid := do
  let a ← sender u j
  let b ← follower u j a
  return ⟨j,a,b⟩

def book (u : Input F P) : List Bid := (List.range (count u)).filterMap (bid u)

variable {a b r s : Nat} {d : Bid}

theorem sender_some (h : sender u j = some a) : Top u j a := by
  have l : LastSpec (Live u j) u.m (sender u j) := last_spec _ _
  rw [h,LastSpec] at l
  exact ⟨l.1,l.2.1,l.2.2⟩

theorem sender_none (h : sender u j = none) : ∀ i < u.m, ¬Live u j i := by
  have l : LastSpec (Live u j) u.m (sender u j) := last_spec _ _
  rw [h] at l
  exact l

theorem gate_of_top (h : Top u j a) : gate u j = a := by
  unfold gate
  cases l : sender u j with
  | none => exact False.elim (sender_none l _ h.row h.live)
  | some i =>
    have z := sender_some l
    exact Nat.le_antisymm (h.max _ z.row z.live) (z.max _ h.row h.live)

theorem gate_exists (h : Live u j r) (hr : r < u.m) : Top u j (gate u j) := by
  unfold gate
  cases l : sender u j with
  | none => exact False.elim (sender_none l _ hr h)
  | some i => exact sender_some l

theorem follow_some (hj : j < count u) (t : Top u j a) (h : follower u j a = some b) :
    Offer u j a b := by
  have l : LastSpec (fun i => wedge u j a i ≠ 0) a (follower u j a) := last_spec _ _
  rw [h,LastSpec] at l
  exact ⟨⟨hj,t.row,Nat.lt_trans l.1 t.row,l.2.1⟩,t,
    fun _ hi nz => l.2.2 _ (t.descend hi nz) nz⟩

theorem rank_one (t : Top u j a) (h : follower u j a = none) :
    ∀ i < u.m, wedge u j a i = 0 := by
  have l : LastSpec (fun i => wedge u j a i ≠ 0) a (follower u j a) := last_spec _ _
  rw [h,LastSpec] at l
  intro i hi
  apply Classical.byContradiction
  intro n
  exact l i (t.descend hi n) n

theorem bid_of_minor (k : Minor u j r s) :
    ∃ a b, bid u j = some ⟨j,a,b⟩ ∧ Offer u j a b := by
  cases h : sender u j with
  | none => exact False.elim (sender_none h _ k.row (liveL k.nz))
  | some a =>
    have t := sender_some h
    cases l : follower u j a with
    | none =>
      have z := rank_one t l
      rcases plucker t.live k.nz with n|n
      · exact False.elim (n (z _ k.row))
      · exact False.elim (n (z _ k.col))
    | some b => exact ⟨a,b,by simp [bid,h,l],follow_some k.line t l⟩

theorem bid_spec (hj : j < count u) (h : bid u j = some d) :
    d.line = j ∧ Offer u j d.top d.mate := by
  cases h₁ : sender u j with
  | none => simp [bid,h₁] at h
  | some a =>
    cases h₂ : follower u j a with
    | none => simp [bid,h₁,h₂] at h
    | some b =>
      have e : bid u j = some ⟨j,a,b⟩ := by simp [bid,h₁,h₂]
      rw [Option.some.inj (h.symm.trans e)]
      exact ⟨rfl,follow_some hj (sender_some h₁) h₂⟩

theorem book_spec (h : d ∈ book u) : Offer u d.line d.top d.mate := by
  obtain ⟨j,hj,l⟩ := List.mem_filterMap.mp h
  obtain ⟨eq,o⟩ := bid_spec (List.mem_range.mp hj) l
  rw [eq]
  exact o

theorem book_of_minor (k : Minor u j r s) :
    ∃ a b, (⟨j,a,b⟩ : Bid) ∈ book u ∧ Offer u j a b := by
  obtain ⟨a,b,l,t⟩ := bid_of_minor k
  exact ⟨a,b,List.mem_filterMap.mpr ⟨j,List.mem_range.mpr k.line,l⟩,t⟩

end PortPivot

