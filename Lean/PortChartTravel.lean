import PortChartReplayCell

/-! Bounded sweep over all ordinary even labels after one physical exchange. A label in an already affected slot is moved using its current position, not its original id. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P} {i j k l r c a b : Nat}


open TensorBlocks (Table)
open StencilPort (header)
open StencilStartup (directory)
open StencilPivotQueue (Pairs words)
variable {t : Table} {d : Bid} {L : Labels} {xs : Pairs}

namespace Replay

structure Partial (t : Table) (u : Input F P) (L : Labels) (a b : Nat)
    (x : Ctrl F P) (j : Nat) (y : Ctrl F P) : Prop where
  frame : Changed t u x y 18
  next : Finger t u j y
  data : ∀ i<count u, holds t u i y (if i<j then (L i).switch a b else L i)

section
omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem Partial.initial (f : Finger t u 0 x) (s : Tracks t u L x) (a b : Nat) :
    Partial t u L a b x 0 x := by
  refine ⟨(Untouched.refl _ _ _).changed _ _,f,?_⟩
  intro i hi
  rw [ite_eq_right (show ¬i<0 by omega)]
  exact s i hi

theorem Partial.advance (p : Partial t u L a b x j y) (h : Touched t u j y z)
    (new : holds t u j z ((L j).switch a b)) :
    Partial t u L a b x (j+1) z := by
  refine ⟨p.frame.trans h.frame,h.next,?_⟩
  intro i hi
  by_cases e : i=j
  · subst i
    rw [ite_eq_left (show j<j+1 by omega)]
    exact new
  · have prior := p.data i hi
    have same := h.other i hi e
    rw [holds,same.1,same.2]
    by_cases earlier : i<j
    · rw [ite_eq_left (show i<j+1 by omega)]
      rw [ite_eq_left earlier] at prior
      exact prior
    · rw [ite_eq_right (show ¬i<j+1 by omega)]
      rw [ite_eq_right earlier] at prior
      exact prior

theorem Partial.finish (p : Partial t u L a b x (count u) y) :
    Tracks t u (switchAll L a b) y := by
  intro i hi
  have s := p.data i hi
  rw [ite_eq_left hi] at s
  exact s

end

def sweep := loop (.le 13 20) cell

theorem sweepRun (sc : Scalars P) (f : Finger t u 0 x) (s : Tracks t u L x)
    (zero : x.index 11=0) (sz : x.index 13=count u) (row : x.index 16=a) (col : x.index 17=b) :
    ∃ y, Runs sc u sweep x y (15*count u+1) ∧ Changed t u x y 18 ∧ Tracks t u (switchAll L a b) y := by
  have step (j : Nat) (hj : j<count u) (y : Ctrl F P) (p : Partial t u L a b x j y) :
      ¬test y (.le 13 20) ∧ ∃ z, Runs sc u cell y z 13 ∧ Partial t u L a b x (j+1) z := by
    have h := p.data j hj
    rw [ite_eq_right (show ¬j<j by omega)] at h
    have k (i : Nat) (hi : i<18) := p.frame.low hi (by decide)
    obtain ⟨z,g,m,done⟩ := cellRun sc p.next hj h ((k 11 (by decide)).trans zero)
      ((k _ (by decide)).trans row) ((k _ (by decide)).trans col)
    exact ⟨by rw [test,p.next.cursor,k _ (by decide),sz];omega,z,g,p.advance m done⟩
  have stop (y : Ctrl F P) (p : Partial t u L a b x (count u) y) : test y (.le 13 20) := by
    rw [test,p.next.cursor,p.frame.low (by decide) (by decide),sz];omega
  obtain ⟨y,g,p⟩ := iterate (Partial t u L a b x) (Partial.initial f s a b) step stop
  exact ⟨y,g.mono (by omega),p.frame,p.finish⟩

end Replay
end PortChart
