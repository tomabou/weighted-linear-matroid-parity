import PortChartSweepDrop

/-! At most one scalar pulse before an actual structural mutation. Sweep repair runs on verified post-clip desks only and does not change the rank or names of axes. -/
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

namespace Sweeper
open Potential (rank)
variable [Std.IsLinearOrder P] [OrderedAdd P]
variable {xs : List Nat}

open Potential (envelope)
variable [DecidableEq P] [LT P] [Std.LawfulOrderLT P]

inductive Check (sc : Scalars P) (u : Input F P) :
    Frontline F P → Books P → Frontline F P → Books P → Nat → Prop
  | stay (s : Frontline F P) (w : Books P) : Check sc u s w s w 0
  | clock {s : Frontline F P} {w : Books P} {δ : Lex P} (old : Station sc u s w)
      (closed : Closed s.desk.s.g s.desk.shelf.M)
      (timed : s.desk.timed (w.cap s.desk s.mark) sc=some δ) (positive : 0<δ) :
      Check sc u s w (s.shift δ) (w.tick s.desk s.mark δ) 1

theorem verify (h : OpenPhase sc u s w) :
    let z := poll sc s w
    ∃ p, Check sc u s w z.1 z.2 p := by
  dsimp only [poll]
  split
  · exact ⟨0,.stay s w⟩
  rename_i notYet
  have no : s.next=none := by
    cases e : s.next with
    | none => rfl
    | some _ => rw [e] at notYet;exact False.elim (notYet rfl)
  have closed : Closed s.desk.s.g s.desk.shelf.M := by
    rcases h.base.armed.ready.halt no with ok|⟨i,j,m,_,_⟩
    · exact ok.2.2
    rw [no,m] at notYet
    exact False.elim (notYet rfl)
  obtain ⟨d,t,pos,_,_⟩ := h.pulse closed
  have legal : s.desk.timed (w.cap s.desk s.mark) sc=some d := by
    rw [Books.capFree h.forward,t]
  rw [t]
  exact ⟨1,.clock h.base closed legal pos⟩

theorem Check.shape {p : Nat} (a : Check sc u s w z u₁ p)
    (h : OpenPhase sc u s w) (q : Clear s) :
    OpenPhase sc u z u₁ ∧ Clear z ∧ rank z.desk z.mark=rank s.desk s.mark ∧
      envelope z=envelope s ∧ p≤1 := by
  cases a with
  | stay => exact ⟨h,q,rfl,rfl,by decide⟩
  | clock old closed timed pos => exact ⟨h.keep (.move old closed timed pos),q.shift _,rfl,rfl,by decide⟩

def mend (s z : Frontline F P) := if s.desk.meet.isSome then sweep z else z

inductive Repair (sc : Scalars P) (u : Input F P) (w : Books P) :
    Frontline F P → Frontline F P → Nat → Prop
  | free (z : Frontline F P) : Repair sc u w z z 0
  | sweep {z : Frontline F P} (trail : Pass sc u w z (order z) (Sweeper.sweep z)) :
      Repair sc u w z (Sweeper.sweep z) z.width

theorem repair (h : OpenPhase sc u s w) (q : Clear s) (e : s.next=some z) :
    let y := mend s z
    ∃ k, Repair sc u (w.next s) z y k ∧ OpenPhase sc u y (w.next s) ∧ Clear y ∧
      rank y.desk y.mark<rank s.desk s.mark ∧ envelope y≤envelope s ∧ k≤envelope s := by
  have ready := h.keep (.zero h.base e)
  have width := (h.base.armed.ready.step e).2.2
  obtain ⟨drop,cases⟩ := q.step h e
  have env : envelope z≤envelope s := by unfold envelope; omega
  have large : z.width ≤ envelope s := Nat.le_trans (Nat.le_add_right _ _) env
  dsimp only [mend]
  split
  · rename_i yes
    rw [ite_eq_left yes] at cases
    obtain ⟨trail,neat,_⟩ := doneOnce ready.base cases
    have size : (sweep z).width=z.width := congrArg List.length trail.structural.2.2.2.1
    have rank' := trail.structural.2.2.2.2.2
    refine ⟨_,.sweep trail,trail.phase ready,neat,?_,?_,large⟩
    · rw [rank'];exact drop
    unfold envelope;rw [rank',size];exact env
  rename_i no
  rw [ite_eq_right no] at cases
  exact ⟨0,.free z,ready,cases,drop,env,Nat.zero_le _⟩

#print axioms verify
#print axioms Check.shape
#print axioms repair
end Sweeper
end Exit
end PortChart
