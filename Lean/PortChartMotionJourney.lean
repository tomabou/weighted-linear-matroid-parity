import PortChartMotionLaunch

/-! A trace on the real reference transitions. Reordering the finite fast query can change which tied witness is read but cannot change the elapsed time. The trace carries no fitted successor certificates. -/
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

variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P]

inductive Journey (sc : Scalars P) (u : Input F P) :
    Frontline F P → Books P → Frontline F P → Books P → Prop
  | zero {s : Frontline F P} {w : Books P} {z : Frontline F P} (old : Station sc u s w) (step : s.next=some z) :
      Journey sc u s w z (w.next s)
  | move {s : Frontline F P} {w : Books P} {δ : Lex P} (old : Station sc u s w) (closed : Closed s.desk.s.g s.desk.shelf.M)
      (timed : s.desk.timed (w.cap s.desk s.mark) sc=some δ) (pos : 0<δ) :
      Journey sc u s w (s.shift δ) (w.tick s.desk s.mark δ)
  | refl (s : Frontline F P) (w : Books P) : Journey sc u s w s w
  | trans {s : Frontline F P} {w : Books P} {z : Frontline F P} {u₁ : Books P} {y : Frontline F P} {u₂ : Books P} (l : Journey sc u s w z u₁) (r : Journey sc u z u₁ y u₂) :
      Journey sc u s w y u₂

omit [DecidableEq P] in
theorem Station.advance (h : Station sc u s w) (closed : Closed s.desk.s.g s.desk.shelf.M)
    (timed : s.desk.timed (w.cap s.desk s.mark) sc=some δ) (pos : 0<δ) :
    Station sc u (s.shift δ) (w.tick s.desk s.mark δ) := by
  have v := h.armed.ready.live
  have first := (Desk.exactly v.sparse).mp timed
  exact h.tick (v.bump closed pos first) (by grind) (Books.capExact first)

variable [LT P] [Std.LawfulOrderLT P]

theorem Station.walk (h : Station sc u s w) (n : Nat) :
    Journey sc u s w (Frontline.loop n s).last (Books.loop n s w) := by
  induction n generalizing s w with
  | zero => exact .refl _ _
  | succ n ih =>
    rw [Frontline.loop,Books.loop]
    cases e : s.next with
    | none => exact .refl _ _
    | some z => exact .trans (.zero h e) (ih (h.next e).1)

theorem Station.journey (h : Station sc u s w) : Journey sc u s w s.run.last (w.run s) :=
  h.walk _

namespace Journey
variable (q : Journey sc u s w z u₁)
include q

theorem after (base : Station sc u s w) : Station sc u z u₁ := by
  induction q with
  | refl _ _ => exact base
  | zero a e => exact (a.next e).1
  | move h c m p => exact h.advance c m p
  | trans _ _ l r => exact r (l base)

theorem forward (base : Forward s.desk s.mark) : Forward z.desk z.mark := by
  induction q with
  | refl _ _ => exact base
  | zero a e => exact (a.next e).2 base
  | move _ _ _ _ => exact base
  | trans _ _ l r => exact r (l base)

omit [LT P] [Std.LawfulOrderLT P] in
theorem basis : z.desk.shelf.B=s.desk.shelf.B := by
  induction q with
  | refl _ _ | move => rfl
  | trans _ _ l r => exact r.trans l
  | @zero a _ y _ e =>
    unfold Frontline.next at e
    cases m : a.desk.meet with
    | none =>
      rw [m] at e
      cases yes : a.desk.discover with
      | none => simp [yes] at e
      | some p =>
        obtain ⟨i,j⟩ := p
        simp only [yes,Option.some.injEq] at e
        subst y; rfl
    | some p =>
      obtain ⟨i,j⟩ := p
      rw [m] at e
      by_cases same : a.desk.ancestorAt i=a.desk.ancestorAt j
      ·   simp only [ite_eq_left same,Option.some.injEq] at e
          subst y
          let c := a.desk.indexedFork i j
          change ((a.desk.route a.mark c).apply a.desk c a.desk.vacant
            (a.desk.vacant+1)).shelf.B=_
          cases a.desk.route a.mark c with
          | fuse => exact (a.desk.shelf.basis _).1
          | scrub | swing => rfl
      simp [same] at e

#print axioms after
#print axioms basis
end Journey
end Exit
end PortChart
