import PortChartMotionSlope
import PortChartMotionCounts

/-! A closed normalized desk with positive defect cannot return no deadline. If it did, every positive trial cap would be a first event. The real movement formulas would keep the signed odd-cut ledger feasible past the finite comparison price of the actual sheared penalty basis. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {i j k l r t b d : Nat}


namespace Exit
open ForestLine.Executable (Book Desk Fork Cutout Clip)
open ParityProgressWitness (height)
open ParityPivotDual (col)
open ParityOptimal (pop_append dummy_price)
variable {a : Desk F P} {mark : Nat → Option Nat} {c : Cutout}

open ParityGuard (Role move)
open ParityShieldPort (depth)
open ForestLine (Touch)
open ForestLine.Executable (Frontline)
variable {w : Books P} {δ : Lex P}

open ForestLine.Executable.Desk (Response)
open ParityGuard (Closed)
open ParityDefect (single defect)
variable {s z y : Frontline F P} {u₁ u₂ : Books P} {response : Response}

variable [Std.IsLinearOrder P] [OrderedAdd P]
namespace Station
variable (h : Station sc u s w)
include h

theorem beyond (closed : Closed s.desk.s.g s.desk.shelf.M)
    (empty : s.desk.timed (w.cap s.desk s.mark) sc=none) (pos : 0<δ) :
    Station sc u (s.shift δ) (w.tick s.desk s.mark δ) := by
  have live := h.armed.ready.live
  have dead := (Desk.ended live.sparse).mp empty
  have trial : ParityGuard.First s.desk.s.g (fun v=>v=δ+δ) s.desk.shelf.M (δ+δ) := by
    refine ⟨.inl rfl,?_⟩
    intro v yes
    rcases yes with rfl|edge
    · exact Std.le_refl _
    exact False.elim (dead _ (.inr edge))
  refine h.tick (live.bump closed pos trial) (by grind) ?_
  intro k m fall
  obtain ⟨v,x,_⟩ := Books.capBelow m fall
  exact False.elim (dead v (.inl x))

theorem hasTime (free : Free u s.desk s.mark) (even : u.m%2=0)
    (deficit : 0<defect s.desk.shelf.B (graph u))
    (closed : Closed s.desk.s.g s.desk.shelf.M) :
    ∃ δ,s.desk.timed (w.cap s.desk s.mark) sc=some δ := by
  obtain ⟨lim,upto⟩ := h.horizon free even deficit
  cases e : s.desk.timed (w.cap s.desk s.mark) sc with
  | some t => exact ⟨t,rfl⟩
  | none =>
    have eps : 0<(ParityPrice.scalars sc).unitW := by
      have := (ParityPrice.scalars sc).positive;grind
    have more : ∃ d:Lex P,0<d ∧ lim<d := by
      by_cases le : lim≤0
      · exact ⟨_,eps,by grind⟩
      exact ⟨lim+(ParityPrice.scalars sc).unitW,by grind,by grind⟩
    obtain ⟨d,hp,gt⟩ := more
    have no := upto d (by grind) (h.beyond closed e hp)
    grind

theorem timeIn {R C : List Nat} (free : Free u s.desk s.mark) (even : u.m%2=0)
    (deficit : 0<defect s.desk.shelf.B (graph u))
    (closed : Closed s.desk.s.g s.desk.shelf.M)
    (rows : R.Perm s.desk.shelf.rows) (cols : C.Perm s.desk.shelf.cols) :
    ∃ δ,s.desk.orderedTime (w.cap s.desk s.mark) R C sc=some δ := by
  rw [Desk.order_eq h.armed.ready.live.sparse rows cols]
  exact h.hasTime free even deficit closed

theorem uncapped (free : Free u s.desk s.mark) (even : u.m%2=0)
    (deficit : 0<defect s.desk.shelf.B (graph u))
    (closed : Closed s.desk.s.g s.desk.shelf.M)
    (forward : Forward s.desk s.mark) :
    ∃ δ,s.desk.timed none sc=some δ ∧ 0<δ ∧
      Station sc u (s.shift δ) (w.tick s.desk s.mark δ) ∧
      ¬Closed (s.shift δ).desk.s.g (s.shift δ).desk.shelf.M := by
  obtain ⟨d,e⟩ := h.hasTime free even deficit closed
  rw [Books.capFree forward] at e
  have check := h.orderedForward (δ:=d) closed (.refl _) (.refl _) forward
  rw [Desk.order_eq h.armed.ready.live.sparse (.refl _) (.refl _)] at check
  exact ⟨d,e,check e⟩

#print axioms beyond
#print axioms hasTime
#print axioms uncapped
end Station
end Exit
end PortChart
